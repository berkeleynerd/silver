module

public import Silver.ScalarWorkerScannerCalls
public import Silver.ScalarBasicStatementOriginal

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open ScalarExpression.Native ApplicationPackages NativeText

/-- The zero returned by a failed token and every byte reachable from the
current packed unit are legal operands for the surrounding scanner. -/
def Position (file : OriginalFile) (p : Nat) : Prop :=
  p = 0 ∨ file.first ≤ p ∧ p ≤ file.prefixBytes.length + 1

theorem Position.bound {file p} (h : Position file p) : p ≤ file.prefixBytes.length + 1 :=
  h.elim (fun zero => zero ▸ Nat.zero_le _) And.right

theorem Position.token {file p} (atP : Position file p) (s : String) (word : Bool) (nonempty : 0 < s.toList.length) :
    Position file (fixedAfter file.prefixBytes p s word) := by
  by_cases failed : fixedAfter file.prefixBytes p s word = 0
  · exact Or.inl failed
  · obtain zero | ⟨first, bound⟩ := atP
    · exact False.elim (fixedAfter_nonzero failed zero)
    · exact Or.inr ⟨Nat.le_trans first (Nat.le_of_lt (Expressions.model_fixed_advances _ _ _ _ bound nonempty failed)),
        fixedAfter_result_bound _ _ _ _ nonempty⟩

theorem Position.afterName {file p} (atP : Position file p) :
    Position file (nameAfter file.prefixBytes (skipAt file.prefixBytes p)) := by
  let text := file.prefixBytes
  by_cases failed : nameAfter text (skipAt text p) = 0
  · exact Or.inl failed
  have name := Expressions.model_name_advances text (skipAt text p) failed
  obtain zero | ⟨first, bound⟩ := atP
  · subst p
    simp [skipAt] at name
  · have skip := skipAt_advances text p bound (Nat.ne_of_gt name.1)
    exact Or.inr ⟨Nat.le_trans first (Nat.le_trans skip (Nat.le_of_lt name.2)), Expressions.model_name_valid ..⟩

theorem Position.integer {file : OriginalFile} {p : Nat} {read : Nat → FullResult}
    (atP : Position file p) (zero : (read 0).after = 0)
    (law : IntegerAdvances file.prefixBytes p read) : Position file (read p).after := by
  obtain stopped | ⟨first, limit⟩ := atP
  · exact Or.inl (stopped ▸ zero)
  obtain failed | ⟨advanced, bounded⟩ := law p (Nat.le_refl _) limit
  · exact Or.inl failed
  · exact Or.inr ⟨Nat.le_trans first (Nat.le_of_lt advanced), bounded⟩

/-- A source call retains the actual native context, cell array, catalogue,
incoming flow and policy. The model and grammar describe the corresponding
original-source result for that invocation. -/
structure OperandFrame (file : OriginalFile) where
  context : Predicate.Native.Context
  cells : ArrayBindings.InitializerCells.Storage
  catalog : Visibility.Catalog
  policy : NativeInput.Policy
  facts : ActiveFlow
  model : ActiveFlow → Flow
  bodies : Bodies
  lengths : ConditionGrammar file.prefixBytes

def OperandFrame.inputs {file} (r : OperandFrame file) : Workers.Inputs :=
  ⟨file.prefixBytes, r.context, r.cells, r.catalog, r.policy⟩

noncomputable def OperandFrame.reference {file} (r : OperandFrame file) : NativeInput.Calls :=
  NativeInput.callsAt file r.context.model r.catalog r.policy r.facts r.model r.bodies r.lengths

structure OperandFrame.Agreement {file} (r : OperandFrame file) (lib : PhysicalLibrary) : Prop where
  valid : r.inputs.valid
  flow : Predicate.Native.ValidFlow r.context r.facts
  suffix : ∀ q, file.first ≤ q → q ≤ file.prefixBytes.length + 1 →
    ReaderCallsAt lib.toPhysicalWorkers file r.inputs r.facts q r.reference

theorem OperandFrame.Agreement.atPosition {file r lib} (h : OperandFrame.Agreement (file := file) r lib)
    {p : Nat} (atP : Position file p) :
    ReaderCallsAt lib.toPhysicalWorkers file r.inputs r.facts p r.reference := by
  obtain rfl | ⟨first, bound⟩ := atP
  · refine ⟨(integer_zero lib _ _ h.valid h.flow).trans ?_, ?_, fun _ => rfl⟩
    · exact (ArrayWriteNative.integer_zero ..).symm
    · rw [condition_zero lib _ _ h.valid h.flow]
      rfl
  · exact h.suffix p first bound

theorem OperandFrame.advances {file} (r : OperandFrame file) (p : Nat) :
    IntegerAdvances file.prefixBytes p r.reference.integer :=
  integer_result_advances ⟨r.context.model, r.catalog, r.policy.watch⟩
    ((reachedSource file r.context.model r.catalog r.policy.mask r.model r.bodies r.lengths).integer r.policy.mode r.facts)
    r.bodies (r.model r.facts) p

theorem OperandFrame.integerPosition {file} (r : OperandFrame file) {p} (cursor : Position file p) :
    Position file (r.reference.integer p).after :=
  cursor.integer (congrArg (fun v : FullResult => v.after) (ArrayWriteNative.integer_zero ..)) (r.advances p)

theorem OperandFrame.Agreement.string {file r lib} (h : OperandFrame.Agreement (file := file) r lib)
    {p} (atP : Position file p) :
    (lib.strings r.inputs r.facts).expression p =
      ValueAtom.readInFlow file r.context.model r.catalog r.policy r.facts r.model r.bodies r.lengths p :=
  string_call lib file r.context r.cells r.catalog r.policy r.facts r.model r.bodies r.lengths
    h.valid h.flow h.suffix p (atP.imp_right And.left) atP.bound

def bodyInputs (text : Source) (context : Predicate.Native.Context) (catalog : Visibility.Catalog)
    (policy : NativeInput.Policy) (initials : ArrayBindings.Initials := []) : Workers.Inputs :=
  ⟨text, context, ArrayBindings.InitializerCells.ofList (initials.map Integer.Interval.singleton), catalog, policy⟩

def scalar (w : PhysicalWorkers) (text : Source) (ctx : Predicate.Native.Context) : Assignments.Native.Readers text where
  integer _ p facts catalog := w.integerAt (bodyInputs text ctx catalog NativeInput.ordinary) facts p
  boolean _ p facts catalog :=
    let value := w.out.read .condition (bodyInputs text ctx catalog NativeInput.ordinary) p facts facts.count
    (value.value, value.reads)

def array (w : PhysicalWorkers) (text : Source) (ctx : Predicate.Native.Context) : ArrayWriteNative.Readers text where
  integer _ p facts catalog policy cells := w.integerAt (bodyInputs text ctx catalog policy cells) facts p
  condition := (scalar w text ctx).boolean

def output (w : PhysicalWorkers) (text : Source) (ctx : Predicate.Native.Context) : OutputStatement.Reader :=
  fun _ p facts catalog => (w.strings (bodyInputs text ctx catalog NativeInput.ordinary) facts).expression p

def textReaders (w : PhysicalWorkers) (text : Source) (ctx : Predicate.Native.Context) (catalog : Visibility.Catalog)
    (facts : ActiveFlow) : TextAssignment.Native.Readers :=
  let args := bodyInputs text ctx catalog NativeInput.ordinary
  let integer := w.integerAt args facts
  ⟨CharacterAtom.read text ctx.model integer, fun p => IndexedAtom.read text ctx.model p true integer,
    (w.strings args facts).expression⟩

def procedure (w : PhysicalWorkers) (file : OriginalFile) (ctx : Predicate.Native.Context) : ProcedureCallNative.ReadInput :=
  fun _ p facts catalog formal policy initials =>
    NativeInput.implementation.eval (w.inputCalls file (bodyInputs file.prefixBytes ctx catalog policy initials) facts) formal p

def statementFrame {file} (site : BasicStatement.Site file) (policy : NativeInput.Policy) : OperandFrame file :=
  ⟨site.ctx, ArrayBindings.InitializerCells.ofList [], site.catalog, policy, site.before.scan.facts,
    site.ctx.model.flow, site.sources.bodies site.catalog, site.sources.lengths [] site.ctx.model⟩

attribute [local irreducible] reachedSource integerResult ValueAtom.readInFlow Assignments.Native.Body.apply

theorem scalar_statement {file} (s : BasicStatement.Site file) (lib : PhysicalLibrary) (kind : Assignments.Native.Kind)
    (entered : Position file s.before.scan.position) (calls : (statementFrame s NativeInput.ordinary).Agreement lib) :
    (Assignments.Native.implementation kind).execute (scalar lib.toPhysicalWorkers file.prefixBytes s.ctx)
        s.ctx.model s.catalog s.before =
      (Assignments.Native.implementation kind).execute (Assignments.Native.scalarReaders s.sources)
        s.ctx.model s.catalog s.before := by
  let p := scalarAssignmentStart file.prefixBytes s.before.scan
  have reached : Position file p := entered.afterName.token ":=" false (by decide)
  have read := calls.atPosition reached
  have integer : (scalar lib.toPhysicalWorkers file.prefixBytes s.ctx).integer s.ctx.model p s.before.scan.facts s.catalog =
      (Assignments.Native.scalarReaders s.sources).integer s.ctx.model p s.before.scan.facts s.catalog := by
    apply read.1.trans
    simp only [OperandFrame.reference, statementFrame, NativeInput.callsAt, NativeInput.concrete, NativeInput.ordinary,
      Assignments.Native.scalarReaders, Assignments.Native.originalReaders]
  have boolean : (scalar lib.toPhysicalWorkers file.prefixBytes s.ctx).boolean s.ctx.model p s.before.scan.facts s.catalog =
      (Assignments.Native.scalarReaders s.sources).boolean s.ctx.model p s.before.scan.facts s.catalog := by
    apply read.2.1.trans
    simp only [OperandFrame.reference, statementFrame, NativeInput.callsAt, NativeInput.concrete, NativeInput.ordinary,
      Assignments.Native.scalarReaders, Assignments.Native.originalReaders]
    rfl
  cases kind <;> simp only [Assignments.Native.Body.execute, Assignments.Native.implementation,
    Assignments.Native.Kind.value, ← show p = scalarAssignmentStart file.prefixBytes s.before.scan from rfl, integer, boolean]

theorem output_statement {file} (s : BasicStatement.Site file) (lib : PhysicalLibrary) (op : OutputStatement.Op)
    (first : file.first ≤ s.before.scan.position) (bound : s.before.scan.position ≤ file.prefixBytes.length + 1)
    (calls : (statementFrame s NativeInput.ordinary).Agreement lib) :
    OutputStatement.arm op file.prefixBytes s.ctx s.catalog (output lib.toPhysicalWorkers file.prefixBytes s.ctx) s.before =
      OutputStatement.arm op file.prefixBytes s.ctx s.catalog
        (OutputStatement.ordinaryReader file s.text.static s.text.lengths) s.before := by
  let start := op.start file.prefixBytes s.ctx.model s.before.scan
  have cursor : Position file start.position := by
    by_cases failed : start.position = 0
    · exact Or.inl failed
    · have extent := op.start_extent bound failed
      exact Or.inr ⟨Nat.le_trans first (Nat.le_of_lt extent.1), extent.2⟩
  have result := calls.string cursor
  rw [OutputStatement.arm_eq, OutputStatement.arm_eq]
  rw [op.start_facts]
  exact congrArg (fun v => if OutputStatement.denied start v then Basic.Outcome.returned (Basic.invalid s.before)
    else Basic.Outcome.ordinary (OutputStatement.updated file.prefixBytes s.before start v)) result

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
