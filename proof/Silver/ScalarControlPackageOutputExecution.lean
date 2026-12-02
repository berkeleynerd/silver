module

public import Silver.ScalarControlPackageOutputSequence
public import Silver.ScalarInitializerPackageReaderShapes

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Predicate Compose Packages PackageBindings ApplicationPackages
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers ApplicationPackageBodies
open ReadEffects.Locality

private theorem OutputAt.start {file catalog static formal s out v} (source : OutputAt file catalog static formal s out v)
    (bounded : s.frame.position ≤ file.prefixBytes.length + 1) :
    s.frame.position < outputStart file.prefixBytes s := by
  let text := file.prefixBytes
  let first := skipAt text s.frame.position
  let last := nameAfter text first
  have position : outputStart text s ≠ 0 := by
    intro zero
    have read := source.read
    dsimp only [OutputPrefix.readInput, NativeInput.readAt] at read
    change OutputPrefix.inputStart file.prefixBytes s.frame = 0 at zero
    simp only [readReachedInput, zero, ↓reduceIte, reduceCtorEq] at read
  have name := Expressions.model_name_advances text first (Expressions.model_fixed_input_nonzero text last ":=" false position)
  exact Nat.lt_trans (Nat.lt_of_le_of_lt (skipAt_advances text s.frame.position bounded (Nat.ne_of_gt name.1)) name.2)
    (Expressions.model_fixed_advances text last ":=" false (Expressions.model_name_valid text first) (by decide) position)

private theorem output_shape {file : OriginalFile} {ctx catalog static facts formal p v}
    (arrays : ctx.arrayNames = []) (bounded : p ≤ file.prefixBytes.length + 1)
    (read : NativeInput.readAt file ctx catalog NativeInput.ordinary facts ctx.flow static
      (initializerLengths file.prefixBytes ctx) formal p = some v) : PackageShape.Input v.value := by
  let lengths := initializerLengths file.prefixBytes ctx
  let r := reachedSource file ctx catalog NativeInput.ordinary.mask ctx.flow static lengths
  let g := reachedInputs file ctx NativeInput.ordinary.mask facts ctx.flow static
    (r.integer .allElements facts) (r.condition .allElements)
  have original := (g.recognizes formal p v bounded).mp read
  have children : PackageReaderShapes.ReadersShape r := PackageReaderShapes.source arrays (PackageReaderShapes.lengths _ _)
  exact PackageReaderShapes.inputs arrays (children.integer _ _) (children.condition _) original

/-- The original physical context is shared by every RHS. It supplies the
expression, all checked obligations, and scalar locality for every nested
actual, including rows in procedures which are never called. -/
structure CheckedOutput (file : OriginalFile) (ctx : ParseContext) (static : Bodies)
    (row : OutputPrefix.Row) : Prop where
  source : PayloadFacts file (callerAt ctx) (OutputPrefix.inputStart file.prefixBytes row.frame) row.input
  checked : row.input.value.term.check (callerAt ctx) (checkAt (expressionActualOps (callerAt ctx)) row.input.value.nested static)
    (ExpressionFunctions.initialFlow ctx) (formalType (procedurePrefixFormal row.formal) ctx.arrayTypes) = true
  discharged : Predicate.discharged (NativeInput.obligations row.input (callerAt ctx) static
    (ExpressionFunctions.initialFlow ctx) (formalType (procedurePrefixFormal row.formal) ctx.arrayTypes)) = true
  shape : PackageShape.Input row.input.value

attribute [local irreducible] reachedSource NativeInput.readAt initializerLengths

theorem OutputsAt.checked {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out)
    (first : file.first ≤ s.frame.position) (bound : s.frame.position ≤ file.prefixBytes.length + 1)
    (readers : Statements.ReaderFacts file (context s) catalog static (initializerLengths file.prefixBytes (context s)))
    (arrays : (context s).ArraysReady file.prefixBytes) (empty : (context s).arrayNames = []) :
    ∀ row ∈ rows, CheckedOutput file (context s) static row := by
  induction source with
  | nil => simp
  | skip _ _ ih => exact ih first bound readers arrays empty
  | @add i rest s next rows out v step _ ih =>
    have changed := congrArg (fun q => procedurePrefixContext q 0) step.fields
    have ctx : context next = context s := changed
    have later := ih (Nat.le_trans first (Nat.le_of_lt step.progress))
      (step.following ▸ fixedAfter_result_bound _ _ ";" false (by decide)) (ctx ▸ readers) (ctx ▸ arrays) (ctx ▸ empty)
    rw [ctx] at later
    intro row member
    rcases List.mem_cons.mp member with rfl | tail
    · let c := context s
      let facts := procedurePrefixFacts s.frame 0
      let formal := procedurePrefixFormal (outputFormal (info.parameterAt i))
      let p := outputStart file.prefixBytes s
      have start : file.first ≤ p := Nat.le_trans first (Nat.le_of_lt (step.start bound))
      have bounded : p ≤ file.prefixBytes.length + 1 := fixedAfter_result_bound _ _ ":=" false (by decide)
      have read : NativeInput.readAt file c catalog NativeInput.ordinary facts c.flow static
        (initializerLengths file.prefixBytes c) formal p = some v := step.read
      have ready : facts.path.Bounded := by
        change (initialFacts c.hasArguments).Bounded
        cases c.hasArguments
        · exact Nat.zero_le _
        · exact PathFacts.Context.initial_bounded (Nat.le_refl _)
      obtain ⟨original, checked, discharged⟩ := NativeInput.readAt_checked (file := file) (ctx := c) (catalog := catalog)
        (policy := NativeInput.ordinary) (facts := facts) (bodies := static) (lengths := initializerLengths file.prefixBytes c)
        (formal := formal) (p := p) (input := v) readers.readers start bounded
        (ScalarMetadata.initial_compatible ..) ready arrays readers.body read
      exact ⟨original, checked, discharged, output_shape (file := file) (ctx := c) (catalog := catalog) (static := static) (facts := facts)
        (formal := formal) (p := p) empty bounded read⟩
    · exact later row tail

theorem OutputsAt.execution {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out)
    (first : file.first ≤ s.frame.position) (bound : s.frame.position ≤ file.prefixBytes.length + 1)
    (readers : Statements.ReaderFacts file (context s) catalog static (initializerLengths file.prefixBytes (context s)))
    (arrays : (context s).ArraysReady file.prefixBytes) (empty : (context s).arrayNames = [])
    {reached : Bodies} (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ flow, body.Sound ((callerAt (context s)).Allows flow))
    {state} (allowed : (callerAt (context s)).Allows (ExpressionFunctions.initialFlow (context s)) state) :
    Predicate.discharged (OutputPrefix.schemas s.frame 0 static rows) = true ∧
      ∃ values, OutputPrefix.evaluate s.frame 0 reached state rows = some values ∧
        ArgumentsFit (rows.map (OutputPrefix.Row.domain s.frame 0)) values := by
  have observed := source.checked first bound readers arrays empty
  constructor
  · apply List.all_eq_true.mpr
    intro obligation member
    obtain ⟨row, present, included⟩ := List.mem_flatMap.mp member
    exact List.all_eq_true.mp (observed row present).discharged obligation included
  · exact OutputPrefix.checked_evaluation (fun row member => ⟨(observed row member).source,
      (observed row member).checked⟩) same safe allowed

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
