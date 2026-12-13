module

public import Silver.ProtectedSpecification
public import Silver.ScalarInitializerPackageGlobalProjection

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose PackageBindings ApplicationPackageDeclarations ScalarFunctions.Initializers
open PackageObjectNative

/-- With Local false and Protected_Component true, Package_Object_At uses
the object-local name check and Hide_Outer. The type, constraint and both
initializer branches keep the caller's own operations. -/
theorem readComponent_execution (calls : Calls)
    (text : Source) (frame : ParserState) (info : Metadata) (catalog : ScalarFunctions.Visibility.Catalog) :
    run calls text frame info false catalog true =
      let base := calls.base
      let first := base.skip text frame.position
      let last := base.nameAfter text first
      let colon := base.take text last (.symbol ":")
      let constant := base.take text colon (.word "constant")
      let name : NameSpan := ⟨first, last⟩
      let result := if !base.validName text name || decide (colon = 0) ||
          !ApplicationPackageNames.scopedNameFresh text info name true then invalidObject
        else objectTyped base text frame info first last colon constant false
          {invalidObject with name, frame := base.hideOuter text frame info name}
      ⟨result, emptyStateSet⟩ := by
  obtain ⟨base, integer, boolean⟩ := calls
  let calls : Calls := ⟨base, integer, boolean⟩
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
