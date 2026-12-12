module

public import Silver.ScalarInitializerPackageLocalSequence
public import Silver.ScalarInitializerPackageSeedSource
public import Silver.ScalarInitializerObjectObligations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackagePhysical
open Occurrence Occurrence.Mixed Compose Predicate Packages ExpressionFunctions PackageStored
open PackageObjectNative ApplicationPackageRoutineClosedFrames PackageNative ApplicationPackageBodies

/-- The semicolon primitive bounds the returned physical cursor, including
all rejected parses. No initializer or object success is a premise. -/
theorem object_cursor (file : OriginalFile) (reader : BooleanElaboration.Native.Reader)
    (cells : ArrayBindings.InitializerCells.Storage) (state info localObject catalog) :
    (run (calls file reader cells) file.prefixBytes state info localObject catalog).object.frame.position ≤
      file.prefixBytes.length + 1 := by
  by_cases rejected : (run (calls file reader cells) file.prefixBytes state info localObject catalog).object.frame.position = 0
  · rw [rejected]; exact Nat.zero_le _
  · obtain ⟨named, typed, value, first, second, parsed, done, _⟩ := source rejected
    have a := congrArg PackageObjectNative.Frame.text (name_header first)
    have b := congrArg PackageObjectNative.Frame.text (type_header second)
    change named.text = file.prefixBytes at a
    change typed.text = named.text at b
    have third : value.text = typed.text := by
      split at parsed
      · have fields := congrArg PackageObjectNative.Frame.text (scalar_header parsed)
        exact fields
      · have fields := congrArg PackageObjectNative.Frame.text (boolean_header parsed)
        exact fields
    have text := third.trans (b.trans a)
    have live : (finish (calls file reader cells) value).object.frame.position ≠ 0 := done ▸ rejected
    have bounded := (finish_window rfl live).2.1
    rw [text, done] at bounded
    exact bounded

/-- The object callback is specialized to the exact original unit being
walked. Its bounded cursor comes from the physical token reader above. -/
noncomputable def nativeObject (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (state : ParserState) (info : PackageBindings.Metadata) (localObject : Bool) (catalog : Visibility.Catalog) : NativeObject :=
  let result := run (calls file reader cells) file.prefixBytes state info localObject catalog
  ⟨result.object, result.reads, Nat.le_trans (object_cursor file reader cells state info localObject catalog) (Nat.add_le_add_right length 1)⟩

noncomputable def withObjects (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage) (c : OrdinaryCalls) : OrdinaryCalls :=
  {c with object := fun _ => nativeObject file length reader cells}

private theorem final_begin {c text h catalog state final}
    (source : LocalsAt c text h catalog state final) :
    c.primitives.takeToken text final.frame.position (.word "begin") ≠ 0 := by
  induction source with
  | done _ opening => exact opening
  | step _ _ _ _ _ _ ih => exact ih

/-- Physical declaration success supplies both automatic check discharge
and execution on every fitting invocation. The output stores, including
captured initializer values, are computed from those same original rows. -/
theorem locals_elaboration {file : OriginalFile} {bound ctx catalog prior c h state final}
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (valid : file.Valid) (length : file.prefixBytes.length ≤ maxSourceLength)
    (extent : file.prefixBytes.length ≤ bound) (path : ctx.path = entryContext)
    (library : catalog.library = h.signature.info) (role : catalog.role = .packageRoutine ∨ catalog.role = .protectedAction)
    (safe : prior.Valid ctx.schema) (summaries : prior.StoredReads h.signature.info)
    (capacity : h.signature.info.states.length ≤ PackageBindings.maxStates)
    (take : c.primitives.takeToken = tokenAfter)
    (accepted : enteredLocals (withObjects file length reader cells c) file.prefixBytes h catalog state = some final)
    (before : Facts) (start : file.first ≤ state.frame.position)
    (position : state.frame.position ≤ file.prefixBytes.length + 1)
    (stored : LocalState bound h.signature.info ctx state.frame before)
    (known : SameDeclarations (CatalogDeclarations.lookup catalog state.frame.arrayNames.types)
      (prior.bodies (initialState ctx.schema)))
    (globals : ∀ i, 0 < i → i ≤ h.signature.info.states.length →
      (h.signature.info.stateAt i).name.first < state.frame.position) :
    ∃ rows after,
      LocalDeclarations file bound (withObjects file length reader cells c) h catalog prior ctx state before rows final ∧
      fixedAfter file.prefixBytes final.frame.position "begin" true ≠ 0 ∧
      Formed ctx before rows ∧ checkDeclarations ctx before rows = some after ∧
      LocalState bound h.signature.info ctx final.frame after ∧
      Predicate.discharged (initializerChecks ctx before rows) = true ∧
      (∀ d ∈ rows, d.PackageShape prior) ∧
      (∀ cell ∈ packageInitializerReads prior rows, cell ∈ h.signature.info.effectCells final.reads) ∧
      final.frame.directCallees = packageInitializerCallees state.frame.directCallees rows ∧
      (∀ (args : Inputs) (stores : Stores), args.Fits ctx → before.Fits args stores →
        ∃ out, executeDeclarations args stores rows = some out ∧ after.Fits args out ∧
          Extends before stores after out ∧ Trace ctx args before stores rows after out) := by
  have original := enteredLocals_source accepted
  obtain ⟨rows, after, sourceRows, formed, checked, kept, _, _, shapes, effects, _, callees⟩ :=
    locals_sequence reader cells valid extent path library role safe summaries capacity
      (fun _ => rfl) original before start position stored known globals
  have begins := final_begin original
  change c.primitives.takeToken file.prefixBytes final.frame.position (.word "begin") ≠ 0 at begins
  rw [take] at begins
  exact ⟨rows, after, sourceRows, begins, formed, checked, kept, initializerChecks_discharge formed checked,
    shapes, effects, callees, fun args stores entry fit => ordered_execution entry formed checked fit⟩

end Silver.ScalarFunctions.Initializers.PackagePhysical
