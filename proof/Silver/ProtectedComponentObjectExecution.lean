module

public import Silver.ProtectedSpecification
public import Silver.ScalarInitializerPackageGlobalProjection

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose PackageBindings ApplicationPackageDeclarations ScalarFunctions.Initializers
open PackageObjectNative

/-- A private component in the protected specification uses the complete
Package_Object_At execution with Local false and Protected_Component true.
The scoped name check, hidden frame, scalar value and rejection paths are
determined by the same source bytes on both sides. -/
theorem readComponent_execution (reader : BooleanElaboration.Native.Reader) (other : Calls)
    (text : Source) (frame : ParserState) (info : Metadata) (catalog : ScalarFunctions.Visibility.Catalog) :
    run {other with base := modelObjectCalls reader} text frame info false catalog true =
      ⟨readComponent reader text frame info, emptyStateSet⟩ := by
  unfold readComponent
  generalize modelObjectCalls reader = base
  let calls : Calls := {other with base}
  let first := base.skip text frame.position
  let last := base.nameAfter text first
  let colonEnd := base.take text last (.symbol ":")
  let name : NameSpan := ⟨first, last⟩
  change ((nameStep calls (initial calls text frame info false catalog true)).map
    (fun s => (Tree.typed (.values .finished)).eval calls s)).getD {} = _
  cases valid : base.validName text name with
  | false =>
    dsimp only [first, last, name] at valid
    simp [calls, initial, nameStep, valid]
  | true =>
    dsimp only [first, last, name] at valid
    by_cases zero : colonEnd = 0
    · dsimp only [first, last, colonEnd] at zero
      simp [calls, initial, nameStep, valid, zero]
    · dsimp only [first, last, colonEnd] at zero
      cases fresh : ApplicationPackageNames.scopedNameFresh text info name true with
      | false =>
        dsimp only [first, last, name] at fresh
        simp [calls, initial, nameStep, valid, zero, fresh]
      | true =>
        dsimp only [first, last, name] at fresh
        by_cases dead : (base.hideOuter text frame info name).position = 0
        · dsimp only [first, last, name] at dead
          simp [calls, initial, nameStep, valid, zero, fresh, dead, objectTyped]
        · dsimp only [first, last, name] at dead
          simp [calls, initial, nameStep, valid, zero, fresh, dead, typed_global]

end Silver.Packages.ProtectedObjects.Specification
