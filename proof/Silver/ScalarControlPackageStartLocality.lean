module

public import Silver.ScalarControlPackageStart

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Predicate Packages PackageBindings ApplicationPackageFrameLayout ApplicationPackageFormalStorage
open ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageInitializers
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers

theorem OutputsAt.row_context {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) :
    ∀ row ∈ rows, procedurePrefixContext row.frame 0 = context s := by
  induction source with
  | nil => simp
  | skip _ _ ih => exact ih
  | add step _ ih =>
    intro row member
    rcases List.mem_cons.mp member with rfl | later
    · rfl
    · have fields := congrArg (fun f => procedurePrefixContext f 0) step.fields
      exact (ih row later).trans fields

/-- The physical output initializer list sees one preappend frame. It reads
the same values on two invocations that agree at its stored read locations. -/
private theorem output_evaluation_agrees {file : OriginalFile} {info : Metadata} {s : InitializationFrame}
    {rows : List OutputPrefix.Row} {static : Bodies} {p : Prefix} {schema : StateSchema} {cells : List Cell}
    (prefixValid : p.Valid schema) (checked : ∀ row ∈ rows, CheckedOutput file (context s) static row)
    (contexts : ∀ row ∈ rows, procedurePrefixContext row.frame 0 = context s)
    (covered : ∀ cell ∈ rows.flatMap (outputReads file.prefixBytes.length info p), cell ∈ cells)
    {left right : ScalarFunctions.Frame} (leftFit : schema.Fits left) (rightFit : schema.Fits right)
    (same : EqualOn cells left right) (stores : Stores) :
    let frame := layout file.prefixBytes.length info (context s)
    OutputPrefix.evaluate s.frame 0 (p.bodies right) ((PackagePhysical.runtime right stores).state frame) rows =
      OutputPrefix.evaluate s.frame 0 (p.bodies left) ((PackagePhysical.runtime left stores).state frame) rows := by
  let frame := layout file.prefixBytes.length info (context s)
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have head := checked row List.mem_cons_self
    have rowContext := contexts row List.mem_cons_self
    have locations : SharedAgreement (ReadEffects.Footprint.complete frame p.reads row.input.value.term row.input.value.nested)
        (PackagePhysical.runtime left stores).shared (PackagePhysical.runtime right stores).shared := by
      refine ⟨same.mono (fun cell found => covered cell (List.mem_append_left _ ?_)), rfl⟩
      change cell ∈ ReadEffects.Footprint.complete (layout file.prefixBytes.length info (procedurePrefixContext row.frame 0))
        p.reads row.input.value.term row.input.value.nested
      rw [rowContext]
      exact found
    have first := ReadEffects.Locality.complete_agrees ((PackagePhysical.runtime left stores).state frame) frame
      (callerAt (context s)) row.input.value.nested row.input.value.term prefixValid leftFit rightFit head.shape.1 head.shape.2 locations
    have rest := ih (fun x member => checked x (List.mem_cons_of_mem _ member))
      (fun x member => contexts x (List.mem_cons_of_mem _ member))
      (fun cell member => covered cell (List.mem_append_right _ member))
    change row.input.value.term.evaluate (evaluateAt (expressionActualOps (callerAt (procedurePrefixContext s.frame 0)))
        row.input.value.nested (p.bodies right)) ((PackagePhysical.runtime right stores).state (layout file.prefixBytes.length info (context s))) =
      row.input.value.term.evaluate (evaluateAt (expressionActualOps (callerAt (procedurePrefixContext s.frame 0)))
        row.input.value.nested (p.bodies left)) ((PackagePhysical.runtime left stores).state (layout file.prefixBytes.length info (context s))) at first
    simp only [OutputPrefix.evaluate, rest, first]

/-- Binding the same inputs and specification constants, running the local
declarations, then evaluating and installing the output initializers yields
equal invocation locals on the stored footprint. -/
theorem Initialization.agrees {file : OriginalFile} {c : OrdinaryCalls} {h : PackageHeader} {locals ready : InitializationFrame}
    {code : Initialization} {seeds : List ConstantSeed} {p : Prefix} {schema : StateSchema} {cells : List Cell}
    {static : Bodies} {text last}
    (original : code.Original file c h locals ready text last seeds p schema)
    (valid : p.Valid schema)
    (declared : ∀ d ∈ code.declarations, d.PackageShape p)
    (localReads : ∀ cell ∈ packageInitializerReads p code.declarations, cell ∈ cells)
    (checked : ∀ row ∈ code.outputs, CheckedOutput file (context (begun c file.prefixBytes locals)) static row)
    (contexts : ∀ row ∈ code.outputs, procedurePrefixContext row.frame 0 = context (begun c file.prefixBytes locals))
    (outputCells : ∀ cell ∈ code.outputs.flatMap (outputReads file.prefixBytes.length h.signature.info p), cell ∈ cells)
    {left right : ScalarFunctions.Frame} (leftFit : schema.Fits left) (rightFit : schema.Fits right)
    {args first second} (same : EqualOn cells left right)
    (a : code.enter file h (begun c file.prefixBytes locals) seeds p left args = some first)
    (b : code.enter file h (begun c file.prefixBytes locals) seeds p right args = some second) : first.Agrees cells second := by
  rw [original.enter_eq_frozen] at a b
  let bound := bindInputs Initializers.emptyFrame (routineInputs h.signature.info h.item) args
  have seeded := constantSeeds_agree (left := ⟨left, bound⟩) (right := ⟨right, bound⟩) ⟨same, rfl⟩ seeds
  let start (g : ScalarFunctions.Frame) := invocationFrame g (routineInputs h.signature.info h.item) args (seeds.map ConstantSeed.initializer)
  have locals : (start right).locals = (start left).locals := seeded.locals
  obtain ⟨ls, lrun, later⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨rs, rrun, finish⟩ := Option.bind_eq_some_iff.mp b
  change executeDeclarations (packageInputs right) (freshStores (start right).locals) code.declarations = some rs at rrun
  rw [locals] at rrun
  rw [package_initializers_agree (left := packageInputs left) (right := packageInputs right) valid declared leftFit rightFit
    rfl rfl (same.mono localReads)] at rrun
  have stores : rs = ls := Option.some.inj (rrun.symm.trans lrun)
  subst rs
  obtain ⟨lv, lvalues, lbound⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨rv, rvalues, rbound⟩ := Option.bind_eq_some_iff.mp finish
  have values := output_evaluation_agrees valid checked contexts outputCells leftFit rightFit same ls
  have equal : rv = lv := Option.some.inj (rvalues.symm.trans (values.trans lvalues))
  subst rv
  cases lbound
  cases rbound
  exact ⟨⟨same, rfl⟩, rfl, rfl, rfl, rfl⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
