module

public import Silver.ApplicationTaskEntries
public import Silver.ApplicationPackageNamesMeaning

@[expose] public section

/-! All six entry helpers use the same typed Ada expression, declaration and
command semantics as Package_Signature_At. Source extraction checks these
trees separately from the equations for imported names and header readers. -/
namespace Silver.ApplicationPackageNames.EntryNative
open ApplicationNative Compose PackageBindings
open Compose.Expressions (ValidText ValidCursor ValidToken model_name_valid model_skip_valid)

set_option backward.dsimp.instances true
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

inductive Fn : Ty → Type
  | take : Fn (.arrow .source (.arrow .number (.arrow .token .number)))
  | word : Fn (.arrow .source (.arrow .number (.arrow .spelling .number)))
  | skip : Fn (.arrow .source (.arrow .number .number))
  | nameAfter : Fn (.arrow .source (.arrow .number .number))
  | lookup : Fn (.arrow .source (.arrow .metadata (.arrow .nameSpan .number)))
  | isEntry : Fn (.arrow .source (.arrow .number .truth))
  | barrier : Fn (.arrow .source (.arrow .number .nameSpan))
  | free : Fn (.arrow .source (.arrow .metadata .truth))

def names : FunctionNames Fn
  | _, .take => ["take_token"]
  | _, .word => ["package_word"]
  | _, .skip => ["skip_at"]
  | _, .nameAfter => ["name_after"]
  | _, .lookup => ["packages", ".", "lookup_state"]
  | _, .isEntry => ["entry_at"]
  | _, .barrier => ["barrier_name"]
  | _, .free => ["entry_free"]

abbrev E := Expr Fn

def op2 (fn : Fn (.arrow a (.arrow b c))) (x : E a) (y : E b) : E c :=
  .app (.app (.function fn) x) y

def text : E .source := .variable "text"
def info : E .metadata := .variable "info"
def position : E .number := .variable "position"
def limit : E .number := .add (.sourceLast text) (.number 1)
def keyword (word : String) : E .number := .app (op2 .word text position) (.word word)
def first : E .number := .variable "first"
def next : E .number := .variable "next"
def cell : E .number := .variable "cell"
def row (i : E .number) : E .routine := .index .routine info i
def declared (i : E .number) : E .truth := op2 .isEntry text (.field .routineSpecFirst (row i))
def completed (i : E .number) : E .truth := op2 .isEntry text (.field .routineBodyFirst (row i))

def introducer : Body Fn .number where
  name := "procedure_or_entry"
  declarations := [⟨.number, "next", ["literal_position"], true,
    some (.app (op2 .take text position) (.token (.word "procedure"))), [], none⟩]
  commands := .returned (.group (.ite (.eq next (.number 0)) (keyword "entry") next))

def isEntry : E .truth :=
  .andThen (.le position limit) (.ne (keyword "entry") (.number 0))

def guardName : Body Fn .nameSpan where
  name := "barrier_name"
  declarations := [⟨.number, "first", ["literal_position"], true,
    some (.group (.ite (.gt position limit) (.number 0) (op2 .skip text (keyword "when")))), [], none⟩]
  commands := .returned (.nameSpan first (op2 .nameAfter text first))

def after : E .number :=
  .ite (.andThen (.variable "completing")
    (op2 .isEntry text (.field .routineBodyFirst (.variable "item"))))
    (.field .nameAfter (op2 .barrier text position)) position

def free : E .truth :=
  .forAll "i" (.number 1) (.field .routineCount info)
    (.andThen (.not (declared (.variable "i"))) (.not (completed (.variable "i"))))

def rejected : E .truth :=
  .orElse (.orElse (.orElse (.orElse (.orElse
    (.ne (.field .routineCount info) (.number 2))
    (.ne (.field .protectedRoutineCount info) (.number 2)))
    (declared (.number 1))) (completed (.number 1)))
    (.not (declared (.number 2)))) (.not (completed (.number 2)))

def check : Body Fn .truth where
  name := "valid_task_entries"
  declarations := [⟨.number, "cell", ["packages", ".", "state_id"], false, none, [], none⟩]
  commands := .list [
    .choose (op2 .free text info) (.returned (.truth true)) .nothing,
    .choose rejected (.returned (.truth false)) .nothing,
    .assign (.variable "cell") (.app (op2 .lookup text info)
      (op2 .barrier text (.field .nameAfter (.field .routineBodyName (row (.number 2)))))),
    .returned (.andThen (.inRange cell (.number 1) (.field .protectedStateCount info))
      (.kindEq (.field .declarationKind (.index .state info cell)) (.scalarKind .boolean)))]

abbrev WellFormed : Prop :=
  introducer.wellFormed names = true ∧ isEntry.wellFormedRoot names = true ∧
  guardName.wellFormed names = true ∧ after.wellFormedRoot names = true ∧
  free.wellFormedRoot names = true ∧ check.wellFormed names = true

abbrev Scoped : Prop :=
  introducer.scoped [(.source,"text"),(.number,"position")] = true ∧
  isEntry.scoped [(.source,"text"),(.number,"position")] = true ∧
  guardName.scoped [(.source,"text"),(.number,"position")] = true ∧
  after.scoped [(.source,"text"),(.number,"position"),(.routine,"item"),(.truth,"completing")] = true ∧
  free.scoped [(.source,"text"),(.metadata,"info")] = true ∧
  check.scoped [(.source,"text"),(.metadata,"info")] = true

theorem trees : WellFormed ∧ Scoped := by decide +kernel

/-- Hierarchical interpretations. The three local helper slots below are
discharged by isEntry_eq, guardName_eq and free_eq on all positions and
metadata before being used by their callers. -/
def functions (calls : Native.Calls) : ApplicationNative.Calls Fn
  | _, .take => calls.takeToken
  | _, .word => Native.wordEquation calls
  | _, .skip => calls.skip
  | _, .nameAfter => calls.nameAfter
  | _, .lookup => calls.lookupState
  | _, .isEntry => entryAt
  | _, .barrier => barrierName
  | _, .free => entryFree

def locals (s : Source) (pos : Nat := 0) (table : Metadata := {}) (item : Routine := {})
    (completing : Bool := false) : Locals
  | .source, "text" => s
  | .number, "position" => pos
  | .metadata, "info" => table
  | .routine, "item" => item
  | .truth, "completing" => completing
  | ty, _ => ty.default

variable {calls : Native.Calls} (ok : Native.PrimitiveMeaning calls) {s : Source}

include ok in
theorem introducer_eq (valid : ValidText s) (pos : Nat) (bounded : ValidCursor s pos) :
    introducer.eval (functions calls) (locals s pos) = procedureOrEntry tokenAfter s pos := by
  change (if decide (calls.takeToken s pos (.word "procedure") = 0) then
      Native.wordEquation calls s pos "entry" else calls.takeToken s pos (.word "procedure")) = _
  rw [ok.takeToken s valid pos _ bounded (by unfold ValidToken; decide),
    Native.word_meaning calls ok s valid pos bounded "entry" (by decide) (by decide)]
  simp only [decide_eq_true_eq]
  rfl

include ok in
theorem isEntry_eq (valid : ValidText s) (pos : Nat) :
    isEntry.eval (functions calls) (locals s pos) = entryAt s pos := by
  change (decide (pos ≤ s.length + 1) && decide (Native.wordEquation calls s pos "entry" ≠ 0)) = _
  by_cases bounded : pos ≤ s.length + 1
  · rw [Native.word_meaning calls ok s valid pos bounded "entry" (by decide) (by decide)]
    rfl
  · simp [entryAt, bounded]

include ok in
theorem guardName_eq (valid : ValidText s) (pos : Nat) :
    guardName.eval (functions calls) (locals s pos) = barrierName s pos := by
  let p := if decide (pos > s.length + 1) then 0 else calls.skip s (Native.wordEquation calls s pos "when")
  change (⟨p, calls.nameAfter s p⟩ : NameSpan) = _
  have firstEq : p = (barrierName s pos).first := by
    simp only [p, barrierName, decide_eq_true_eq]
    split
    · rfl
    · rename_i inside
      rw [Native.word_meaning calls ok s valid pos (Nat.le_of_not_gt inside) "when" (by decide) (by decide)]
      apply ok.skip s valid
      dsimp only [packageWord]
      split
      · exact model_name_valid s _
      · exact Nat.zero_le _
  rw [firstEq, ok.nameAfter s valid]
  · rfl
  · dsimp only [barrierName]
    split
    · exact Nat.zero_le _
    · apply model_skip_valid
      dsimp only [packageWord]
      split
      · exact model_name_valid s _
      · exact Nat.zero_le _

theorem after_eq (c : Native.Calls) (s : Source) (pos : Nat) (item : Routine) (completing : Bool) :
    after.eval (functions c) (locals s pos {} item completing) = afterBarrier s pos item completing := by
  rfl

theorem free_eq (c : Native.Calls) (s : Source) (table : Metadata) :
    free.eval (functions c) (locals s 0 table) = entryFree s table := by
  change ((List.range (table.routines.length + 1 - 1)).all fun i =>
    !entryAt s (table.routineAt (1 + i)).specFirst && !entryAt s (table.routineAt (1 + i)).bodyFirst) = _
  simp only [entryFree, Nat.add_comm 1, Nat.add_sub_cancel]

include ok in
theorem check_eq (s : Source) (table : Metadata) :
    check.eval (functions calls) (locals s 0 table) = validTaskEntries s table := by
  change (if entryFree s table then true else if taskHeadersRejected s table then false else
    let id := calls.lookupState s table (taskBarrier s table)
    decide (1 ≤ id ∧ id ≤ table.protectedStateCount) && decide ((table.stateAt id).kind = .boolean)) = _
  rw [ok.lookupState]
  rfl

end Silver.ApplicationPackageNames.EntryNative
