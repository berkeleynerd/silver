module

public import Silver.ScalarControlApplicationStatement
public import Silver.ProtectedApplicationBasicOriginal

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate ApplicationPackages
open Ordinary (OriginalBody Scope)

/-- Original-source interpretation of the current application statement.
The basic branch is the complete protected-call wrapper; control branches
retain the same source-selected guard, child calls and loop rejection. -/
noncomputable def fullStatement {file} (p : OriginalBody file) (child : Tail)
    (scope : Scope) (input : ApplicationScan) : ApplicationScan :=
  match select scope input with
  | .invalid => Basic.invalid input
  | .conditional => Application.conditional p child scope input
  | .loop => Loop.statement .application (p.loopSite scope input) (loopCalls child scope)
  | .basic => Packages.ProtectedObjects.ApplicationBasic.read (p.site scope input)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
