module

public import Silver.LocalInputSourceRaw

@[expose] public section

namespace Silver.LocalInput.Scanner.Native

set_option maxHeartbeats 900000
set_option maxRecDepth 10000

def codes : List Code := [.invalid, .buffer, .integer, .boolean, .main,
  .thenArm, .elseArm, .loopBody, .nextArm, .lastArm, .closeBlock,
  .readCall, .outputCall, .basic, .finish]

inductive Choice
  | single (kind : Code)
  | interval (low high : Code)
  | alternatives (first second third : Code)

def Choice.includes (code : Code) : Choice → Bool
  | .single k => decide (code = k)
  | .interval l h => decide (codes.idxOf l ≤ codes.idxOf code ∧ codes.idxOf code ≤ codes.idxOf h)
  | .alternatives x y z => decide (code = x ∨ code = y ∨ code = z)

inductive Edit
  | reject
  | push (nonempty : Bool)
  | advance (nonempty : Bool)
  | replace (marker : Marker) (nonempty : Bool)
  | pop (nonempty : Bool)
  | statement (nonempty : Bool) (read output : Code)
  | finish (finished : Bool)

structure Case where
  choice : Choice
  edit : Edit

/-- Each choice is checked in source order. The alternatives for a
simple statement share a write, with independent tests for both flags. -/
def casesTable : List Case :=
  [⟨.single .invalid, .reject⟩,
   ⟨.interval .buffer .loopBody, .push false⟩,
   ⟨.single .nextArm, .advance false⟩,
   ⟨.single .lastArm, .replace .elseArm false⟩,
   ⟨.single .closeBlock, .pop true⟩,
   ⟨.alternatives .readCall .outputCall .basic, .statement true .readCall .outputCall⟩,
   ⟨.single .finish, .finish true⟩]

def select (kind : Code) : List Case → Edit
  | [] => .reject
  | c :: cs => if c.choice.includes kind then c.edit else select kind cs

def Edit.enabled (s : State) : Edit → Bool
  | .reject => false
  | .push _ => s.frames.length != maxSourceLength
  | .replace .. | .pop _ => s.frames.length != 0
  | _ => true

def Edit.apply (s : State) (e : Raw) : Edit → State
  | .reject => {s with position := 0}
  | .push full =>
    match e.op with
    | .push frame => {s with position := e.after, frames := frame :: s.frames, nonempty := full}
    | _ => {s with position := 0}
  | .advance full => {s with position := e.after, nonempty := full}
  | .replace m full =>
    {s with position := e.after, frames := .marker m e.after :: s.frames.tail, nonempty := full}
  | .pop full => {s with position := e.after, frames := s.frames.tail, nonempty := full}
  | .statement full read output =>
    {s with
      position := e.after
      nonempty := full
      reads := s.reads || decide (e.kind = read)
      outputs := s.outputs || decide (e.kind = output)}
  | .finish done => {s with position := e.after, finished := done}

def execute (table : List Case) (text : Source) (s : State) (item : Raw) : State :=
  let bad := {s with position := 0}
  if s.position + 1 ≤ item.after ∧ item.after ≤ text.length + 1 then
    let change := select item.kind table
    if change.enabled s then change.apply s item else bad
  else bad

/-- The full transition equivalence includes all fifteen event codes,
stack overflow and underflow, and invalid cursor intervals. -/
theorem execute_eq (t : Source) (s : State) (e : Raw) :
    execute casesTable t s e = transition t s e.after e.op := by
  rcases e with ⟨kind, pos, n⟩
  cases kind <;> rfl

def Plan.step (a : Plan) (table : List Case) (l : Leaves) (t : Source) (s : State) :=
  execute table t s (a.readEvent l t.length s)

theorem step_eq (t : Source) (s : State) :
    plan.step casesTable (standard t) t s = step t s := by
  rw [Plan.step, readEvent_eq, execute_eq, erase_op, erase_after]
  rfl

/-- The only data in a fixed-size slot outside the active prefix are
stale writes. Neither reverse lookup nor Top can observe them. -/
structure Storage where
  count : Nat
  cells : Nat → Raw

def Frame.raw : Frame → Raw
  | .marker .main p => ⟨.main, p, {}⟩
  | .marker .thenArm p => ⟨.thenArm, p, {}⟩
  | .marker .elseArm p => ⟨.elseArm, p, {}⟩
  | .binding .buffer n p => ⟨.buffer, p, n⟩
  | .binding .integer n p => ⟨.integer, p, n⟩
  | .binding .flag n p => ⟨.boolean, p, n⟩
  | .binding .index n p => ⟨.loopBody, p, n⟩

def Represents (st : Storage) (fs : Frames) : Prop :=
  st.count = fs.length ∧ st.count ≤ maxSourceLength ∧
  ∀ i f, fs[i]? = some f → st.cells (st.count - i) = Frame.raw f

def Storage.store (st : Storage) (i : Nat) (v : Raw) : Storage :=
  ⟨i, fun j => if i = j then v else st.cells j⟩

theorem represents_empty : Represents ⟨0, fun _ => {}⟩ [] := by simp [Represents]

theorem Represents.push {st : Storage} {fs : Frames} (h : Represents st fs) (f : Frame)
    (room : st.count ≠ maxSourceLength) :
    Represents (st.store (st.count + 1) (Frame.raw f)) (f :: fs) := by
  rcases h with ⟨count, limit, slots⟩
  refine ⟨by simp [Storage.store, count], ?_, ?_⟩
  · dsimp only [Storage.store]; omega
  · intro i x found
    cases i with
    | zero =>
      have eq : f = x := by simpa using found
      simp [Storage.store, eq]
    | succ i =>
      have prev : fs[i]? = some x := found
      have ne : st.count + 1 ≠ st.count - i := by omega
      simp only [Storage.store, Nat.add_sub_add_right, ne, ↓reduceIte]
      exact slots i x prev

theorem Represents.pop {st : Storage} {fs : Frames} {f : Frame} (h : Represents st (f :: fs)) :
    Represents {st with count := st.count - 1} fs := by
  rcases h with ⟨count, limit, slots⟩
  rw [List.length_cons] at count
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
  intro i x found
  have prev := slots (i+1) x found
  change st.cells (st.count - 1 - i) = _
  rw [show st.count - 1 - i = st.count - (i+1) by omega]
  exact prev

theorem Represents.replace {st : Storage} {fs : Frames} {f : Frame} (h : Represents st (f :: fs))
    (x : Frame) : Represents (st.store st.count (Frame.raw x)) (x :: fs) := by
  have count := h.1
  rw [List.length_cons] at count
  have lower : st.count - 1 < maxSourceLength := by have := h.2.1; omega
  have replaced := h.pop.push x (Nat.ne_of_lt lower)
  change Represents (st.store (st.count - 1 + 1) (Frame.raw x)) (x :: fs) at replaced
  rw [show st.count - 1 + 1 = st.count by omega] at replaced
  exact replaced

theorem Represents.last {st : Storage} {fs : Frames} (h : Represents st fs) (i : Nat) (f : Frame)
    (slot : fs[i]? = some f) : 1 ≤ st.count - i ∧ st.cells (st.count - i) = Frame.raw f := by
  have bound : i < fs.length := (List.getElem?_eq_some_iff.mp slot).1
  have count := h.1
  exact ⟨by omega, h.2.2 i f slot⟩

end Silver.LocalInput.Scanner.Native
