module

public import Silver.LocalInputSourcePlan

@[expose] public section

namespace Silver.LocalInput.Scanner.Native

set_option maxHeartbeats 300000
set_option maxRecDepth 12000

/-- Native Event, before attaching declaration initializers, reference
keys, predicate literals, or bounds from the original source. -/
inductive Code
  | invalid | buffer | integer | boolean | main | thenArm | elseArm | loopBody
  | nextArm | lastArm | closeBlock | readCall | outputCall | basic | finish
  deriving DecidableEq

def Code.object : Value → Code
  | .buffer _ => .buffer
  | .integer _ => .integer
  | .flag _ => .boolean

structure Raw where
  kind : Code := .invalid
  after : Nat := 0
  name : Span := {}

def Raw.op (e : Raw) : Op :=
  match e.kind with
  | .invalid => .bad
  | .buffer => .push (.binding .buffer e.name e.after)
  | .integer => .push (.binding .integer e.name e.after)
  | .boolean => .push (.binding .flag e.name e.after)
  | .main => .push (.marker .main e.after)
  | .thenArm => .push (.marker .thenArm e.after)
  | .elseArm => .push (.marker .elseArm e.after)
  | .loopBody => .push (.binding .index e.name e.after)
  | .nextArm => .nextArm
  | .lastArm => .lastArm
  | .closeBlock => .closeBlock
  | .readCall => .readCall
  | .outputCall => .outputCall
  | .basic => .basic
  | .finish => .finish

def eraseAction (p : Nat) : Action → Raw
  | .invalid => ⟨.invalid, p, {}⟩
  | .object n v => ⟨Code.object v, p, n⟩
  | .start => ⟨.main, p, {}⟩
  | .branch _ => ⟨.thenArm, p, {}⟩
  | .loop n _ _ => ⟨.loopBody, p, n⟩
  | .more _ => ⟨.nextArm, p, {}⟩
  | .otherwise => ⟨.lastArm, p, {}⟩
  | .close => ⟨.closeBlock, p, {}⟩
  | .read .. => ⟨.readCall, p, {}⟩
  | .output _ => ⟨.outputCall, p, {}⟩
  | .skip | .assign .. => ⟨.basic, p, {}⟩
  | .finish => ⟨.finish, p, {}⟩

def erase (e : Event) := eraseAction e.after e.item

theorem erase_mk (p : Nat) (a : Action) :
    erase ⟨p, a⟩ = eraseAction p a := rfl

theorem erase_if (test : Prop) [Decidable test] (yes no : Event) :
    erase (if test then yes else no) = if test then erase yes else erase no := by
  split <;> rfl

theorem erase_failure : erase failure = {} := rfl

theorem erase_after (e : Event) : (erase e).after = e.after := by
  rcases e with ⟨p,a⟩
  cases a <;> rfl

theorem erase_op (e : Event) : (erase e).op = e.item.op e.after := by
  rcases e with ⟨p,a⟩
  cases a with
  | object n v => cases v <;> rfl
  | _ => rfl

theorem flag_eq (t : Source) (pos : Nat) :
    plan.flag (standard t) pos = (flag t pos).1 := rfl

def Plan.declaration (a : Plan) (l : Leaves) (fs : Frames) (n : Span) : Raw :=
  let mark := l.name (l.take n.after a.mark)
  let start := l.take mark.after a.assign
  if !(a.fresh l fs n) then {} else
  if l.isWord mark a.string then
    let item := l.literal start
    if item.value ≠ a.bufferLength then {} else ⟨.buffer, l.take item.after a.semi, n⟩
  else if l.isWord mark a.integer then
    ⟨.integer, l.take (l.number start).after a.semi, n⟩
  else if l.isWord mark a.boolean then
    ⟨.boolean, l.take (a.flag l start) a.semi, n⟩
  else {}

theorem declaration_eq (t : Source) (fs : Frames) (n : Span) :
    plan.declaration (standard t) fs n = erase (declaration t fs n) := by
  simp +instances only [Plan.declaration, fresh_eq, flag_eq, declaration,
    erase_if, erase_mk, eraseAction, erase_failure, Code.object]
  dsimp +instances only [standard, plan]
  cases fresh t fs n <;> rfl

def Plan.countedLoop (a : Plan) (l : Leaves) (fs : Frames) (pos : Nat) : Raw :=
  let name := l.name pos
  let low := l.number (l.take name.after a.inK)
  let high := l.number (l.take low.after a.range)
  if a.fresh l fs name then ⟨.loopBody, l.take high.after a.loopK, name⟩ else {}

theorem countedLoop_eq (t : Source) (fs : Frames) (pos : Nat) :
    plan.countedLoop (standard t) fs pos = erase (countedLoop t fs pos) := by
  simp +instances only [Plan.countedLoop, fresh_eq, countedLoop, erase_if,
    erase_mk, eraseAction, erase_failure]
  dsimp +instances only [standard, plan]

def Plan.readCall (a : Plan) (l : Leaves) (fs : Frames) (pre : Nat) : Raw :=
  let child := l.take (l.take pre a.input) a.dot
  let read := l.take child a.read
  let line := l.name (l.take read a.left)
  let count := l.name (l.take line.after a.comma)
  let status := l.name (l.take count.after a.comma)
  let x := descend l line fs
  let y := descend l count fs
  let z := descend l status fs
  if x.kind ≠ some .buffer ∨ y.kind ≠ some .integer ∨ z.kind ≠ some .integer ∨
      y.name.first = z.name.first then {}
  else ⟨.readCall, l.take (l.take status.after a.right) a.semi, {}⟩

theorem readCall_eq (t : Source) (fs : Frames) (pre : Nat) :
    plan.readCall (standard t) fs pre = erase (readCall t fs pre) := by
  simp +instances only [Plan.readCall, descend_eq, readCall, erase_if,
    erase_mk, eraseAction, erase_failure]
  dsimp +instances only [standard, plan]

def Plan.ioCall (a : Plan) (l : Leaves) (fs : Frames) (pos : Nat) : Raw :=
  let pre := l.take pos a.dot
  let put := l.take pre a.put
  if put ≠ 0 then
    let item := l.literal (l.take put a.left)
    ⟨.outputCall, l.take (l.take item.after a.right) a.semi, {}⟩
  else a.readCall l fs pre

theorem ioCall_eq (t : Source) (fs : Frames) (pos : Nat) :
    plan.ioCall (standard t) fs pos = erase (ioCall t fs pos) := by
  simp +instances only [Plan.ioCall, readCall_eq, ioCall, erase_if, erase_mk, eraseAction]
  dsimp +instances only [standard, plan]

def Plan.close (a : Plan) (l : Leaves) (last : Nat) (s : State) (pos : Nat) : Raw :=
  if !s.nonempty then {} else
  match s.phase with
  | .main =>
    let finish := l.skip (l.take (l.take pos a.mainName) a.semi)
    if finish = last + 1 ∧ s.reads then ⟨.finish, finish, {}⟩ else {}
  | .thenArm | .elseArm => ⟨.closeBlock, l.take (l.take pos a.ifK) a.semi, {}⟩
  | .loopBody => ⟨.closeBlock, l.take (l.take pos a.loopK) a.semi, {}⟩
  | .declarations => {}

theorem close_eq (t : Source) (s : State) (pos : Nat) :
    plan.close (standard t) t.length s pos = erase (close t s pos) := by
  simp +instances only [Plan.close, close]
  cases s.nonempty
  · rfl
  · cases s.phase <;> try rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp +instances only [standard, plan]
    split <;> rfl

def Plan.statement (a : Plan) (l : Leaves) (last : Nat) (s : State) (n : Span) : Raw :=
  if l.isWord n a.endK then a.close l last s n.after
  else if l.isWord n a.forK then a.countedLoop l s.frames n.after
  else if l.isWord n a.ifK then ⟨.thenArm, a.guard l s.frames n.after (last + 2), {}⟩
  else if l.isWord n a.elsifK then
    if !s.nonempty || decide (s.phase ≠ .thenArm) then {}
    else ⟨.nextArm, a.guard l s.frames n.after (last + 2), {}⟩
  else if l.isWord n a.elseK then
    if !s.nonempty || decide (s.phase ≠ .thenArm) then {} else ⟨.lastArm, n.after, {}⟩
  else if l.isWord n a.nullK then ⟨.basic, l.take n.after a.semi, {}⟩
  else if l.isWord n a.silverIO then a.ioCall l s.frames n.after
  else if (descend l n s.frames).kind = some .flag then
    ⟨.basic, l.take (a.flag l (l.take n.after a.assign)) a.semi, {}⟩
  else {}

theorem arm_complement (s : State) :
    (!s.nonempty || decide (s.phase ≠ .thenArm)) = !armReady s := by
  simp only [armReady, Bool.not_and, decide_not]

theorem statement_eq (t : Source) (s : State) (n : Span) :
    plan.statement (standard t) t.length s n = erase (statement t s n) := by
  simp +instances only [Plan.statement, close_eq, countedLoop_eq, guard_eq, ioCall_eq,
    descend_eq, arm_complement, flag_eq, statement]
  dsimp +instances only [standard, plan]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · cases armReady s <;> rfl
        · split
          · cases armReady s <;> rfl
          · split
            · rfl
            · split
              · rfl
              · split <;> rfl

def Plan.readEvent (a : Plan) (l : Leaves) (last : Nat) (s : State) : Raw :=
  let name := l.name s.position
  if name = {} then {}
  else if s.phase = .declarations then
    if l.isWord name a.beginK then ⟨.main, name.after, {}⟩ else a.declaration l s.frames name
  else a.statement l last s name

theorem readEvent_eq (t : Source) (s : State) :
    plan.readEvent (standard t) t.length s = erase (readEvent t s) := by
  simp +instances only [Plan.readEvent, declaration_eq, statement_eq, readEvent]
  dsimp +instances only [standard, plan]
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

end Silver.LocalInput.Scanner.Native
