module

public import Silver.ScalarInitializerFlatCellAtom
public import Silver.ScalarInitializerFlatCellGroups

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.FlatReader
open Precedence ArrayBindings.InitializerCells StaticCalls TailContracts

private theorem no_user_cursor {user : UserCall} {f : Frame} {text : Source} (empty : f.catalog.role = .noUserCalls) :
    UserCursor user f text := fun called => False.elim (called empty)

theorem primary_cells (left right : UserCall) (text : Source) (names : Environment) (first after : Nat)
    (arrays : ArrayBindings.Table) (metadata : ArrayBindings.ValidTable text arrays) (lc rc : Storage)
    (elaborating : Bool) (p : Nat) (mode : ArrayReadMode) (within : p ≤ text.length + 1) :
    Related (primary left (defaultFrame names first after arrays lc elaborating) text mode p)
      (primary right (defaultFrame names first after arrays rc elaborating) text mode p) := by
  let fl := defaultFrame names first after arrays lc elaborating
  let fr := defaultFrame names first after arrays rc elaborating
  have ul : UserCursor left fl text := no_user_cursor rfl
  have ur : UserCursor right fr text := no_user_cursor rfl
  change Related (primary left fl text mode p) (primary right fr text mode p)
  rw [primary_body left ul metadata within, primary_body right ur metadata within]
  simp only [primaryStep]
  split
  · exact Related.of_observed (default_atom_observed left right (integer (primary left)) (integer (primary right))
      names first after arrays lc rc elaborating text p mode)
  · rename_i opens
    have reach := symbol_bounds within opens
    rw [groupAt_eq _ _ _ _ reach.2, groupAt_eq _ _ _ _ reach.2]
    apply group_at (k := p + 1) _ _ _ (by omega) reach.2
    · intro q advanced bounded
      exact primary_cells left right text names first after arrays metadata lc rc elaborating q mode bounded
    · intro q advanced bounded
      exact Matches.identical _ ((primary_cursor right ur metadata q mode bounded).lower advanced)
termination_by text.length + 1 - p
decreasing_by omega

theorem read_cells (left right : UserCall) (text : Source) (names : Environment) (first after : Nat)
    (arrays : ArrayBindings.Table) (metadata : ArrayBindings.ValidTable text arrays) (lc rc : Storage) (elaborating sign : Bool)
    (p : Nat) (mode : ArrayReadMode) (within : p ≤ text.length + 1) :
    StaticBounds.observed (read left (defaultFrame names first after arrays lc elaborating) text p sign mode).toResult =
      StaticBounds.observed (read right (defaultFrame names first after arrays rc elaborating) text p sign mode).toResult := by
  apply Related.observed
  apply expression_at (k := 0) _ _ _ (Nat.zero_le _) within sign
  · intro q _ bounded
    exact primary_cells left right text names first after arrays metadata lc rc elaborating q mode bounded
  · intro q _ bounded
    exact Matches.identical _ ((primary_cursor right (no_user_cursor (f := defaultFrame names first after arrays rc elaborating) rfl) metadata q mode bounded).lower (Nat.zero_le _))

/-- Varying a captured interval can change the cursor and interval of a dynamic
result. The guard used at the three declaration call sites observes only
static results, whose entire four-field value record is preserved. -/
theorem read_static_table (user : UserCall) {text : Source} {names : Environment} {first after p : Nat}
    (valid : ValidText text) (table : ValidEnvironment text names) (mask : ValidMask text first after)
    {arrays : ArrayBindings.Table} (metadata : ArrayBindings.ValidTable text arrays)
    (cells : Storage) {values : ArrayBindings.Initials} (initials : ArrayBindings.ValidInitials values)
    (elaborating sign : Bool) (mode : ArrayReadMode) (within : p ≤ text.length + 1) :
    StaticBounds.observed (read user (defaultFrame names first after arrays cells elaborating) text p sign mode).toResult =
      StaticBounds.observed (ArrayGrammar.read text p names arrays first after sign values elaborating mode) := by
  refine (read_cells user user text names first after arrays metadata cells (ofList (values.map Integer.Interval.singleton))
    elaborating sign p mode within).trans ?_
  rw [default_table user valid table mask metadata initials elaborating sign mode within]
  rfl

/-- A physical reader called with arbitrary interval cells and default catalogue
agrees with the ordinary table grammar on exactly the static records observed
by a bound or one-element association. Its other records may differ. -/
theorem physical_static_table (a : Physical) (user : UserCall) {text : Source} {names : Environment} {first after p : Nat}
    (valid : ValidText text) (table : ValidEnvironment text names) (mask : ValidMask text first after)
    {arrays : ArrayBindings.Table} (metadata : ArrayBindings.ValidTable text arrays)
    (cells : Storage) {values : ArrayBindings.Initials} (initials : ArrayBindings.ValidInitials values)
    (elaborating sign : Bool) (mode : ArrayReadMode) (within : p ≤ text.length + 1) :
    let f := defaultFrame names first after arrays cells elaborating
    (∀ m, BodyEquations a user f text m) → (∀ m, Returns a f text m) →
    (∀ m, Refines (a.readers m) (a.groups m) f text) →
    StaticBounds.observed (a.expressionAt f text p sign mode).toResult =
      StaticBounds.observed (ArrayGrammar.read text p names arrays first after sign values elaborating mode) := by
  intro f bodies returns workers
  rw [physical_read a user valid metadata (no_user_cursor (f := f) rfl) bodies returns workers within sign mode]
  exact read_static_table user valid table mask metadata cells initials elaborating sign mode within

end Silver.ScalarExpression.Native.OutputReader.FlatReader
