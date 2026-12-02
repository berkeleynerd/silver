module

public import Silver.ScalarInitializerFlatReader
public import Silver.ScalarInitializerFlatSelection

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.FlatReader

theorem CursorFrom.lower {t : Source} {a b q : Nat} (prior : a ≤ b) (span : CursorFrom t b q) : CursorFrom t a q :=
  span.imp_right fun h => ⟨Nat.le_trans prior h.1, h.2⟩

/-- The cursor projection of the native Read_User_Call postcondition. It is
needed only when the physical atom can select a user call. -/
def UserCursor (user : UserCall) (f : Frame) (text : Source) : Prop :=
  f.catalog.role ≠ .noUserCalls → ∀ p, p ≤ text.length + 1 → ∀ mode,
    CursorFrom text p (user text f.execContext p f.facts f.catalog .integer
      ⟨f.maskFirst, f.maskAfter⟩ mode f.watch f.initials).after

private theorem tokenWithin (text : Source) (p byte : Nat) : symbol text p byte ≤ text.length + 1 := by
  by_cases absent : symbol text p byte = 0
  · rw [absent]; exact Nat.zero_le _
  · obtain ⟨_, limit, _, ends⟩ := symbolAt_iff.mpr ⟨rfl, absent⟩
    omega

private theorem indexFrom {f : Frame} {text : Source} {p nameAfter target : Nat} {left right : Primary}
    (name : CursorFrom text p nameAfter)
    (next : From true text (p+1) (left f text .noElements) (right f text .noElements)) :
    Matches true text p (indexAt (integer left) f text nameAfter target) (indexAt (integer right) f text nameAfter target) := by
  simp only [indexAt, ArrayAtom.denotation, ArrayAtom.modelCalls]
  split
  · exact Matches.invalidResult
  · rename_i present
    have opened := (not_or.mp present).1
    have active : nameAfter ≠ 0 := by
      intro z
      simp [z, symbol, skip] at opened
    obtain ⟨atLeast, within⟩ := name.resolve_left active
    have span := symbol_bounds within opened
    have equal : integer left f text (symbol text nameAfter 40) true .noElements =
        integer right f text (symbol text nameAfter 40) true .noElements :=
      (Matches.expressionAt next _ (by omega) span.2 true).same
    rw [equal]
    split
    · exact Matches.invalidResult
    · rename_i success
      have afterName := Nat.lt_of_not_ge (not_or.mp success).1
      exact Matches.identical _ (Or.inr ⟨Nat.le_trans atLeast (Nat.le_of_lt afterName), tokenWithin _ _ _⟩)

private theorem atomFromAll {f : Frame} {text : Source} {p : Nat} {left right : Primary} (user : UserCall)
    (users : ∀ mode, CursorFrom text p (user text f.execContext p f.facts f.catalog .integer
      ⟨f.maskFirst, f.maskAfter⟩ mode f.watch f.initials).after)
    (metadata : ArrayBindings.ValidTable text f.arrays) (within : p ≤ text.length + 1) (mode : ArrayReadMode)
    (next : From true text (p+1) (left f text .noElements) (right f text .noElements)) :
    Matches true text p (AtomSource.evaluate (AtomSource.modelCalls user (indexAt (integer left))) f text p mode)
      (AtomSource.evaluate (AtomSource.modelCalls user (indexAt (integer right))) f text p mode) := by
  let lc := AtomSource.modelCalls user (indexAt (integer left))
  let rc := AtomSource.modelCalls user (indexAt (integer right))
  let fields := AtomSource.physicalLocals f text p
  let n := ScalarLiteral.read text fields.first
  have name : CursorFrom text p fields.reference.after := by
    have start := skip_bounds text p within
    rcases (QualifiedNames.read_bounds text _ start.2).2.2 with z | ⟨advanced, bounded⟩
    · exact Or.inl z
    · exact Or.inr ⟨Nat.le_trans start.1 (Nat.le_of_lt advanced), bounded⟩
  have evaluated (v : AtomSource.Value) : Matches true text p
      (v.eval lc f text p fields mode n) (v.eval rc f text p fields mode n) := by
    cases v <;> simp only [AtomSource.Value.eval, lc, rc, AtomSource.modelCalls]
    case invalid => exact Matches.invalidResult
    case literal => exact Matches.number (skip_bounds text p within).1 (skip_bounds text p within).2 false
    case scalar => exact ⟨rfl, name⟩
    case call => exact ⟨rfl, users mode⟩
    case «attribute» =>
      obtain z | ⟨after, limit, _⟩ := ArrayAttributes.read_contract (names := f.names) (maskFirst := f.maskFirst)
        (maskAfter := f.maskAfter) (rangeQuery := false) within metadata
      · exact ⟨rfl, Or.inl z⟩
      · exact ⟨rfl, Or.inr ⟨Nat.le_of_lt after, limit⟩⟩
    case array => exact indexFrom name next
  rw [AtomSource.evaluate_selected, AtomSource.evaluate_selected]
  exact evaluated (AtomSource.selected f text p mode)


private theorem atomFrom {f : Frame} {text : Source} {p : Nat} {left right : Primary} (user : UserCall)
    (users : UserCursor user f text) (metadata : ArrayBindings.ValidTable text f.arrays) (within : p ≤ text.length + 1)
    (mode : ArrayReadMode) (next : From true text (p+1) (left f text .noElements) (right f text .noElements)) :
    Matches true text p (AtomSource.evaluate (AtomSource.modelCalls user (indexAt (integer left))) f text p mode)
      (AtomSource.evaluate (AtomSource.modelCalls user (indexAt (integer right))) f text p mode) := by
  by_cases role : f.catalog.role = .noUserCalls
  · let absent : UserCall := fun _ _ _ _ _ _ _ _ _ _ => fullInvalid
    have result := atomFromAll (left := left) (right := right) absent (fun _ => Or.inl rfl) metadata within mode next
    simp only [AtomSource.noCallBranches _ _ _ _ _ _ role] at result ⊢
    exact result
  · exact atomFromAll user (users role p within) metadata within mode next

private theorem stepFrom {f : Frame} {text : Source} {p : Nat} {left right : Primary} (user : UserCall)
    (users : UserCursor user f text) (metadata : ArrayBindings.ValidTable text f.arrays) (within : p ≤ text.length + 1)
    (mode : ArrayReadMode) (next : ∀ m, From true text (p+1) (left f text m) (right f text m)) :
    Matches true text p (primaryStep user left f text mode p) (primaryStep user right f text mode p) := by
  simp only [primaryStep]
  split
  · exact atomFrom user users metadata within mode (next .noElements)
  · rename_i opened
    have span := symbol_bounds within opened
    rw [groupAt_eq _ _ _ _ span.2, groupAt_eq _ _ _ _ span.2]
    have pair := Matches.groupAt (next mode) _ span.1 span.2
    exact ⟨pair.same, pair.cursor.lower (Nat.le_succ _)⟩

theorem primary_cursor (user : UserCall) {f : Frame} {text : Source} (users : UserCursor user f text)
    (metadata : ArrayBindings.ValidTable text f.arrays) (p : Nat) (mode : ArrayReadMode) (within : p ≤ text.length + 1) :
    CursorFrom text p (primary user f text mode p).after := by
  let prior : Primary := fun other source m q =>
    if source.length + 1 - q < text.length + 1 - p then primary user other source m q else fullInvalid
  rw [primary]
  change CursorFrom text p (primaryStep user prior f text mode p).after
  apply (stepFrom (left := prior) (right := prior) user users metadata within mode ?_).cursor
  intro m q advanced bounded
  have h : text.length + 1 - q < text.length + 1 - p := by omega
  simp only [prior, h, ↓reduceIte]
  exact Matches.identical _ ((primary_cursor user users metadata q m bounded).lower advanced)
termination_by text.length + 1 - p
decreasing_by omega

/-- On every native reader frame the public primary is exactly the physical
body using the same recursive reader. The recursion guard is erased with
only the original user-call cursor postcondition and array metadata domain. -/
theorem primary_body (user : UserCall) {f : Frame} {text : Source} (users : UserCursor user f text)
    (metadata : ArrayBindings.ValidTable text f.arrays) {p : Nat} (within : p ≤ text.length + 1) (mode : ArrayReadMode) :
    primary user f text mode p = primaryStep user (primary user) f text mode p := by
  conv => lhs; rw [primary]
  apply (stepFrom user users metadata within mode ?_).same
  intro m q advanced bounded
  have h : text.length + 1 - q < text.length + 1 - p := by omega
  dsimp only
  rw [dite_eq_left h]
  exact Matches.identical _ ((primary_cursor user users metadata q m bounded).lower advanced)

/-- Every solution of the unguarded source equations agrees on the complete
record at each bounded cursor. The induction covers group tails and recursive
array indices, including their changes of mode. -/
theorem primary_unique {other : Primary} (user : UserCall) {f : Frame} {text : Source}
    (users : UserCursor user f text) (metadata : ArrayBindings.ValidTable text f.arrays)
    (body : ∀ q m, q ≤ text.length + 1 → other f text m q = primaryStep user other f text m q)
    (p : Nat) (mode : ArrayReadMode) (within : p ≤ text.length + 1) : other f text mode p = primary user f text mode p := by
  rw [body p mode within, primary_body user users metadata within mode]
  apply (stepFrom user users metadata within mode ?_).same
  intro m q advanced bounded
  exact ⟨primary_unique user users metadata body q m bounded, (primary_cursor user users metadata q m bounded).lower advanced⟩
termination_by text.length + 1 - p
decreasing_by omega

end Silver.ScalarExpression.Native.OutputReader.FlatReader
