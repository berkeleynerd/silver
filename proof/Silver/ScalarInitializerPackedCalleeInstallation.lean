module

public import Silver.ScalarInitializerPackedCalleeLocals
public import Silver.ScalarExecutableCalleeResults
public import Silver.ScalarControlPackageLibrary

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Predicate Compose Compose.Expressions Packages Initializers ExpressionFunctions
open ExpressionFunctions.PackageNative ControlNative.PackageBody ApplicationPackageBodies
open ApplicationPackageRoutineClosedFrames ApplicationPackageRoutineSources ApplicationPackageDeclarations
open ApplicationPackageFormalStorage ApplicationPackageFrameLayout ApplicationPackageObjectRows

structure ClosedPackageCode (code : RoutineCode) : Prop where
  declarations : ∀ d ∈ code.init.declarations, ClosedDeclaration d
  outputs : ∀ row ∈ code.init.outputs, ClosedInput row.input.value
  statements : ClosedBlock code.result.isNone code.statements
  returned : ∀ v, code.result = some v → ClosedInput v.value

private theorem packageOutputsClosed {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) (closed : ClosedTextContext (context s)) :
    ∀ row ∈ rows, ClosedInput row.input.value := by
  induction source with
  | nil => simp
  | skip _ _ ih => exact ih closed
  | @add i _ s next rows out v original _ ih =>
    have bound := fixedAfter_result_bound file.prefixBytes
      (nameAfter file.prefixBytes (skipAt file.prefixBytes s.frame.position)) ":=" false (by decide)
    have value := (nativeInputSites (file := file) (ctx := context s) (catalog := catalog)
      (policy := NativeInput.ordinary) (facts := procedurePrefixFacts s.frame 0)
      (model := (context s).flow) (bodies := static) (formal := procedurePrefixFormal (outputFormal (info.parameterAt i)))
      (operand := v) bound original.read).closed closed
    have moved := congrArg (fun q => procedurePrefixContext q 0) original.fields
    have same : context next = context s := moved
    exact List.forall_mem_cons.mpr ⟨value, ih (same ▸ closed)⟩

/-- Every written operator and nested input in an installed ordinary
package routine is checked in its actual post-output frame. The argument
also covers unused functions and procedures. -/
theorem packageInstallationClosed {file : OriginalFile} {length reader cells base globals info env out}
    {specText specEnd seeds i constants}
    (size : ValidText file.prefixBytes) (history : RoutineFrameFacts specText constants file.prefixBytes globals info)
    (started : file.first ≤ globals.position)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (present : (packageHeader file.prefixBytes globals info).frame.position ≠ 0)
    (source : Installation.Original i file (ordinaryCalls file length reader cells base) globals info specText specEnd seeds env out) :
    ClosedPackageCode i.code := by
  let text := file.prefixBytes
  let h := packageHeader text globals info
  let c := ordinaryCalls file length reader cells base
  have order := readSignature_completed_order text globals info signed
  have window : HeaderWindow globals.position h.signature.header.position ((formalIndices h.item).map h.signature.info.parameterAt) :=
    HeaderWindow.of_offsets order.progress order.formals.span order.formals.before
  have written : ApplicationPackageRoutineFrame.routineFrame routineFrameReaders text globals
      h.signature.info h.index h.signature.header.position = h.frame := rfl
  have states : h.signature.info.states = info.states := readSignature_states text globals info true
  have entry := routineFrame_source rfl rfl rfl (states ▸ history.initial) window written present
  have fields : ObjectFields text h.signature.info h.frame :=
    ⟨packageHeader_frame size history.framed history.typed,
      routineFrame_closed (calls := routineFrameReaders) rfl rfl history.tables present, entry.source.scalarFields⟩
  have declarations := packageLocalsClosed size (enteredLocals_source source.localsRead) source.prelude.declarations
    fields entry.source.statesBefore
  have localFrame := (local_fields size history started signed present source.localsRead).1.closed
  have localClosed : ClosedTextContext (context (begun c text i.locals)) := by
    refine ⟨localFrame.pure, ?_, localFrame.names⟩
    change decide (i.locals.frame.dynamicFirst ≠ 0) = false
    simp [localFrame.dynamicFirst]
  obtain ⟨_, outputRead, _⟩ := source.prelude.outputs
  have outputs := packageOutputsClosed outputRead localClosed
  have ready := reached_frame size history started signed present source.localsRead source.outputsRead source.valid
  have frame := ready.closed_context
  have closed : ClosedTextContext (bodyContext h i.ready) := ⟨frame.pure, frame.noArguments, frame.noNames⟩
  have block := source.source.original
  have model : ((bodyMachine file h i.ready (env.functions.bodies (initialState info.stateSchema))).native
    (scope file h i.ready)).model = bodyContext h i.ready :=
    congrArg (fun c : ParseContext => {c with scalarNames := (bodyContext h i.ready).scalarNames})
      (ClosedPhysical.nativeContext_model (bodyContext h i.ready) frame.noArguments)
  have mode : i.code.result.isNone = (bodyContext h i.ready).procedureEffects := by
    have terminal := source.source.returned
    generalize resultEq : i.code.result = result at terminal ⊢
    cases terminal with
    | function kind _ =>
      change h.item.kind = .function at kind
      simp [bodyContext, kind]
    | procedure kind _ _ =>
      change h.item.kind = .procedure at kind
      simp [bodyContext, kind]
  refine ⟨declarations, outputs, ?_, ?_⟩
  · rw [mode]
    exact blockClosed block.source (applicationBodySites (fun _ => rfl) model block.anchored) closed
  · intro v someValue
    have ending := source.source.returned
    rw [someValue] at ending
    cases ending with
    | function _ found => exact returnClosed closed found.original.returned

end Silver.ScalarFunctions.Occurrence.Mixed.Executable
