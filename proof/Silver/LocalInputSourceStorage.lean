module

public import Silver.LocalInputSourceMachine

@[expose] public section

namespace Silver.LocalInput.Scanner.Native

set_option maxHeartbeats 500000

/-- Top observes no inactive slot, including the whole empty stack. -/
def Storage.top (st : Storage) : Code :=
  if st.count = 0 then .invalid else (st.cells st.count).kind

def Code.phase : Code → Phase
  | .main => .main
  | .thenArm => .thenArm
  | .elseArm => .elseArm
  | .loopBody => .loopBody
  | _ => .declarations

theorem Represents.top_eq {st : Storage} {fs : Frames} (h : Represents st fs) :
    st.top.phase = top fs := by
  cases fs with
  | nil => simp [Storage.top, h.1, Code.phase, top]
  | cons f fs =>
    have first := h.2.2 0 f rfl
    rw [Nat.sub_zero] at first
    have nonzero : st.count ≠ 0 := by simp [h.1]
    rw [Storage.top, ite_eq_right nonzero, first]
    cases f with
    | marker m _ => cases m <;> rfl
    | binding k _ _ => cases k <;> rfl

def Found.raw (v : Found) : Raw :=
  match v.kind with
  | none => {}
  | some k => Frame.raw (.binding k v.name v.after)

def reverseLoop (l : Leaves) (n : Span) (cells : Nat → Raw) : Nat → Raw
  | 0 => {}
  | i+1 => if l.equivalent n (cells (i+1)).name then cells (i+1)
           else reverseLoop l n cells i

theorem noMarker (t : Source) (n : Span) (m : Marker) (p : Nat) :
    same t n (Frame.raw (.marker m p)).name = false := by
  cases m <;> simp [same, Frame.raw, Span.Valid]

theorem binding_name (k : Kind) (b : Span) (p : Nat) :
    (Frame.raw (.binding k b p)).name = b := by cases k <;> rfl

theorem Represents.scan {st : Storage} {fs : Frames} (h : Represents st fs)
    (t : Source) (n : Span) :
    reverseLoop (standard t) n st.cells st.count = Found.raw (lookup t n fs) := by
  induction fs generalizing st with
  | nil => rw [h.1]; rfl
  | cons f fs ih =>
    have last := h.2.2 0 f rfl
    have size : st.count = fs.length + 1 := h.1
    rw [Nat.sub_zero, size] at last
    have prev := ih h.pop
    change reverseLoop (standard t) n st.cells (st.count - 1) = _ at prev
    rw [size, Nat.add_sub_cancel] at prev
    rw [size, reverseLoop, last, prev]
    cases f with
    | marker m p =>
      simp only [standard, noMarker, Bool.false_eq_true, ↓reduceIte, lookup]
    | binding k b p =>
      simp only [standard, binding_name, lookup]
      split <;> rfl

def Storage.lookup (l : Leaves) (t : Source) (n : Span) (st : Storage) : Raw :=
  if n.Valid t then reverseLoop l n st.cells st.count else {}

theorem invalid_lookup (t : Source) (fs : Frames) (n : Span) (invalid : ¬n.Valid t) :
    lookup t n fs = {} := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases f <;> simp [lookup, same, invalid, ih]

/-- Arbitrary array contents outside the active prefix cannot change name
resolution. No validity hypothesis on the use is needed. -/
theorem Represents.lookup_eq {st : Storage} {fs : Frames} (h : Represents st fs)
    (c : Library) (t : Source) (valid : Names.ValidText t) (n : Span) :
    st.lookup (native c t) t n = Found.raw (lookup t n fs) := by
  rw [Storage.lookup, leaves_eq c valid]
  split
  · exact h.scan t n
  · rename_i invalid
    rw [invalid_lookup t fs n invalid]
    rfl

end Silver.LocalInput.Scanner.Native
