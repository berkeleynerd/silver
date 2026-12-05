module

public import Silver.ScalarInitializerMainSelectedBody
public import Silver.ScalarInitializerSingleCompile

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Compose Predicate Occurrence Occurrence.Mixed MainWalk ExpressionFunctions Packages

attribute [local irreducible] fromHeader mainScan formResult singleHeader chosenScan

noncomputable abbrev Reading (text : Source) (form : Predicate.Form) :=
  SelectedBody (.single text) {} (singleStart (singleHeader text form.hasArguments) 1) form.hasArguments
    (freshStores emptyFrame) .empty (start text form) (mainScan (.single text) .ordinary (start text form) {})

/-- Compile's public flags and callable metadata refer to the form, original
header, body and footer selected independently of process arguments. -/
structure SelectedCompilation (budget : Source → Bool) (text : Source) (result : PublicResults) where
  form : Predicate.Form
  selection : CompileSelection budget text result form
  footer : Completed text (start text form) (mainScan (.single text) .ordinary (start text form) {})
    (formResult budget text form)
  main : Reading text form
  functions : result.functions = main.final.parser.functions
  procedures : result.procedures = main.final.parser.procedures

theorem selectedCompileExecution {readers budget valid text result}
    (source : FormEquations readers budget valid) (publicResults : PublicContracts (readers.bind budget) text result)
    (accepted : result.accepts = true) : Nonempty (SelectedCompilation budget text result) := by
  obtain ⟨form, selected⟩ := selected_compile source publicResults accepted
  obtain ⟨legal, _, _, _⟩ := acceptedForm selected.accepted
  obtain ⟨positive, body⟩ := readEntry selected.accepted
  have footer := sourceFooter (body ▸ selected.accepted)
  obtain ⟨option, final, rows, checks, declarations⟩ := selectSingleDeclarations legal form positive
  have typed : ({} : PackageBindings.Metadata).Typed := by
    simp [PackageBindings.Metadata.Typed, PackageBindings.NameSpan.Typed]
  have schema : StateSchema.Valid [] := ⟨List.Pairwise.nil, fun _ member => by cases member⟩
  have members : RoutineLibrary.empty.effects = ApplicationPackageCalls.completedEnvironment {} := rfl
  let assigned := (chosenScan text form).assigned || (singleDeclarations text form).control.assignedInFunctions
  obtain ⟨main, _, _, _, _⟩ := selectBody (info := {}) declarations (fun _ => emptyFacts_fits _)
    True.intro typed schema (fun _ absent => by cases absent) .empty members
    (SharedEnvironment.empty_typed []) SharedEnvironment.empty_localOn (RoutineLibrary.empty_validProcedures [])
    (ExpressionFunctions.PackageNative.PrefixFacts.initial {} rfl).procedureSlots .ordinary assigned false footer.body footer.path footer.quiet
  have beginning := main.declarations.replay [] (main.initialFit [])
  have functions := congrArg (fun s : MainPhysical.State => s.control.functions) beginning.physical
  have procedures := congrArg (fun s : MainPhysical.State => s.control.procedures) beginning.physical
  exact ⟨⟨form, selected, body.symm ▸ footer, main, selected.functions.trans functions.symm,
    selected.procedures.trans procedures.symm⟩⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
