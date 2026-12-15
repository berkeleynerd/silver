module

public import Silver.ScalarInitializerMainStatementEntry
public import Silver.ScalarControlApplicationRebinding
public import Silver.ApplicationPackageCallsSemantics
public import Silver.ScalarExpressionFunctionPackageNativeSuccessor

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Packages Occurrence Occurrence.Mixed MainWalk ApplicationPackages ExpressionFunctions

/-- At begin, local procedure calls use the source-ordered Main prefix.
Qualified calls use the completed library's signatures and effect table. -/
theorem AtBegin.statementTables {p args initial stores read final rows checks inherited}
    (source : AtBegin p args initial stores read final rows checks inherited)
    (library : RoutineLibrary) (members : library.effects = ApplicationPackageCalls.completedEnvironment p.library)
    (localOn : library.environment.LocalOn library.effects) (slots : PackageNative.ProcedureSlots p.library library)
    (globals : Frame) (assigned output : Bool) :
    let start := bodyEntry p.file read assigned output
    let scope := statementScope p.file start p.library
    let env : Statements.Environment := ⟨final.functions, final.procedures, library⟩
    SameDeclarations (CatalogDeclarations.lookup scope.catalog scope.ctx.arrayTypes) (env.functions.bodies globals) ∧
      scope.tables.Matches env := by
  cases source.physical
  have catalog := source.frame.functions
  refine ⟨CatalogDeclarations.sameDeclarations (mainCatalog final.parser p.library) final.parser.arrayNames.types final.functions
    catalog.locals.firsts catalog.locals.signatures catalog.slots catalog.count catalog.within globals, ?_⟩
  constructor
  · intro _ id positive inside
    exact source.frame.procedures.lookup positive inside
  · intro _ id positive inside procedure
    have native := ApplicationPackageCalls.completedEnvironment_lookup p.library id positive inside catalog.within
    have row : lookupRoutine library.effects id = some ⟨(p.library.routineAt id).signature p.library,
        (p.library.routineAt id).effects p.library⟩ := by rw [members]; exact native
    have sig := congrArg (Option.map RoutineEffects.signature) row
    refine ⟨?_, row, slots id positive inside procedure⟩
    change lookupRoutine library.environment.signatures id = some ((p.library.routineAt id).signature p.library)
    rw [localOn.footprints.1]
    simpa only [lookupRoutine, Nat.ne_of_gt positive, ↓reduceIte, List.getElem?_map, Option.map_some] using sig

theorem StatementFrame.family {file start info} (frame : StatementFrame file start info) (tables : Visibility.Catalog → Bodies) :
    ControlNative.Application.Family (statementMachine file (Adapter.contextOf start) tables) (statementScope file start info) := by
  have main : (statementScope file start info).catalog.role = .main := rfl
  refine ⟨fun _ => frame.earlier, ?_, fun _ => rfl, ?_, ?_⟩
  · intro role
    rw [main] at role
    contradiction
  · intro names
    exact ordinaryLengths (file := file) frame.sizes
  · intro role
    rw [main] at role
    contradiction

theorem statement_prior (file : OriginalFile) (start : ScanResult) (info : PackageBindings.Metadata) :
    ControlNative.Application.PriorStates (statementScope file start info) (applicationOf (bodyOf start)) := by
  intro role
  change Visibility.Role.main = .packageRoutine ∨ Visibility.Role.main = .protectedAction at role
  cases role <;> contradiction

end Silver.ScalarFunctions.Initializers.MainPhysical
