module

public import Silver.ApplicationPackageRoutineValidity
public import Silver.ApplicationPackageRoutinePhaseSource

@[expose] public section

namespace Silver.ApplicationPackageRoutineSources
open Compose Compose.Expressions Packages ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageInitializers ApplicationPackageRoutineClosedFrames ApplicationPackageObjectRows
open ApplicationPackageFrameLayout ApplicationPackageExportRows

theorem state_schema_equal {before after : PackageBindings.Metadata} (same : before.states = after.states) :
    before.stateSchema = after.stateSchema := by
  simp only [PackageBindings.Metadata.stateSchema, PackageBindings.Metadata.stateAt, same]

/-- Persistent declaration/history facts at the original completion cursor.
This is an induction invariant, not a source-meaning certificate. It contains
native representation, original declaration origins and interface domains; no
routine/body/result checker or safety premise occurs here. -/
structure RoutineFrameFacts (specText : Source) (constants : ScalarExpression.Environment)
    (text : Source) (globals : ParserState) (info : PackageBindings.Metadata) : Prop where
  framed : ReaderFrame text globals
  typed : info.Typed
  tables : Tables globals
  initial : StateFrame info.states globals
  origin : GlobalScalarOrigins constants info.states globals.scalarNames
  separated : specText.length < globals.position
  declarations : StateDeclarations text info.states
  clear : GlobalRowsClear text info.states (integerRows globals)
  bounds : ∀ state ∈ info.states, state.declaredBounds.isEmpty = false
  declared : DeclaredFormalModes info
  interfaces : InterfaceDomains info
  exports : ∀ item ∈ info.exports, item.name.first < globals.position

end Silver.ApplicationPackageRoutineSources
