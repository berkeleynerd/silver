module

public import Silver.ScalarInitializerPackedOutputReaders
public import Silver.ScalarControlPackageLibrary

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ExpressionFunctions
open PackageNative ConditionNative.Reached ControlNative.PackageBody ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageRoutineSources

/-- Readers at the preappend output assignments and in the postappend
body. Nested loop scopes replace just the native scalar-name environment. -/
structure PackageCompletionReads (w : PhysicalWorkers) (file : OriginalFile) (h : PackageHeader)
    (i : Installation) : Prop where
  outputs : ∀ row ∈ i.code.init.outputs, PackageOutputRead w file h.catalog row
  contextValid : Predicate.Native.ValidContext file.prefixBytes (ApplicationPackageCompletion.nativeContext i.ready)
  initialFlow : Predicate.Native.ValidFlow (ApplicationPackageCompletion.nativeContext i.ready) (input h i.ready).scan.facts
  bodyReaders : ∀ names f, let c := {ApplicationPackageCompletion.nativeContext i.ready with scalarNames := names}
    Predicate.Native.ValidContext file.prefixBytes c → Predicate.Native.ValidFlow c f → BodyReaders w file c h.catalog f

theorem installationCompletionReads {file : OriginalFile} {length reader cells base globals info env out specText specEnd seeds i constants}
    (physical : PhysicalLibrary) (original : file.Valid) (size : ValidText file.prefixBytes)
    (before : RoutineFrameFacts specText constants file.prefixBytes globals info) (started : file.first ≤ globals.position)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (present : (ExpressionFunctions.packageHeader file.prefixBytes globals info).frame.position ≠ 0)
    (within : (ExpressionFunctions.packageHeader file.prefixBytes globals info).catalog.library.completed ≤
      (ExpressionFunctions.packageHeader file.prefixBytes globals info).catalog.library.routines.length)
    (typed : (ExpressionFunctions.packageHeader file.prefixBytes globals info).catalog.library.Typed)
    (writes : CompletedFunctionWrites (ExpressionFunctions.packageHeader file.prefixBytes globals info).catalog.library)
    (source : Installation.Original i file (ordinaryCalls file length reader cells base) globals info specText specEnd seeds env out) :
    PackageCompletionReads physical.toPhysicalWorkers file (ExpressionFunctions.packageHeader file.prefixBytes globals info) i := by
  let h := ExpressionFunctions.packageHeader file.prefixBytes globals info
  let c := ordinaryCalls file length reader cells base
  have header := packageHeader_frame size before.framed before.typed
  obtain ⟨localFields, first, _, opening⟩ := local_fields size before started signed present source.localsRead
  have cursor := ApplicationPackageObjectRows.fixed_window (by decide) opening
  have entry : ReaderFrame file.prefixBytes (begun c file.prefixBytes i.locals).frame := localFields.reader.at_position cursor.2
  obtain ⟨_, rows, _⟩ := source.prelude.outputs
  have ready := reached_frame size before started signed present source.localsRead source.outputsRead source.valid
  have native : FunctionDeclarationNative.NativeValidState file.prefixBytes i.ready.frame :=
    ⟨ready.valid, ready.scalars, ready.closed.names ▸ namesBoundsValid_empty⟩
  refine ⟨packedOutputReads physical h original size header within typed writes rows entry
    (Nat.le_trans first (Nat.le_of_lt cursor.1)),
    FunctionDeclarationNative.body_context_valid _ _ 0 native (Nat.zero_le _),
    (FunctionDeclarationNative.body_initial_valid _ _ 0 native).2.2, ?_⟩
  intro names f
  dsimp only
  intro valid flow
  apply completionContextReaders physical h _ original size header valid rfl _ within typed writes f flow
  change ∀ name ∈ i.ready.frame.names, name.staticLength ≤ maxSourceLength
  rw [ready.closed.names]
  exact fun _ absent => False.elim (List.not_mem_nil absent)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
