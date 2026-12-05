module

public import Silver.ScalarInitializerSingleFormImports
public import Silver.ScalarInitializerSingleCompileSelectors
public import Silver.ScalarInitializerSingleExecution

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Compose Predicate Occurrence Occurrence.Mixed MainWalk ExpressionFunctions ApplicationPackages Packages

theorem metadata_selected {budget text form} (table : RoutineTable)
    (accepted : (formResult budget text form).state.position ≠ 0) :
    metadataSelector.eval table (formResult budget) text = table.project (formResult budget text form).state := by
  cases form with
  | direct => exact ite_eq_left accepted
  | argument =>
    have direct : ¬(formResult budget text .direct).state.position ≠ 0 := by
      intro found
      cases uniqueForm found accepted
    exact (ite_eq_right direct).trans (ite_eq_left accepted)

theorem direct_uses_selected {budget text form}
    (accepted : (formResult budget text form).state.position ≠ 0) :
    ProcedureDirectUsesNative.select (formResult budget) text =
      ProcedureDirectUsesNative.selectedUses (formResult budget text form).state := by
  funext includeLocal
  cases form with
  | direct =>
    exact ite_eq_left accepted
  | argument =>
    have direct : ¬(formResult budget text .direct).state.position ≠ 0 := by
      intro found
      cases uniqueForm found accepted
    exact (ite_eq_right direct).trans (ite_eq_left accepted)

private theorem footerTables (text : Source) (state : ParserState) (body : BodyScan) (queriesValidity : Bool) :
    let last := footerWords.foldl (fixedStep text) (expandBody state body queriesValidity)
    last.state.functions = state.functions ∧ last.state.procedures = state.procedures := ⟨rfl, rfl⟩

attribute [local irreducible] singleDeclarations mainScan

/-- The parser tables survive body expansion and each of the three footer
tokens. They are exactly the declarations installed before the original begin. -/
theorem Completed.tables {budget text form}
    (done : Completed text (start text form) (mainScan (.single text) .ordinary (start text form) {})
      (formResult budget text form)) :
    (formResult budget text form).state.functions = (singleDeclarations text form).control.functions ∧
    (formResult budget text form).state.procedures = (singleDeclarations text form).control.procedures := by
  rw [done.returned]
  exact footerTables text (start text form).state _ _

structure CompileSelection (budget : Source → Bool) (text : Source) (result : PublicResults)
    (form : Predicate.Form) : Prop where
  accepted : (formResult budget text form).state.position ≠ 0
  unique : ∀ other, (formResult budget text other).state.position ≠ 0 → other = form
  context : (Names.readContext text).ioWith = true ∧
    (form.hasArguments = true → (Names.readContext text).argumentsWith = true)
  arguments : result.arguments = form.hasArguments
  assigned : result.assigned = (formResult budget text form).assigned
  output : result.output = (formResult budget text form).output
  functions : result.functions = (singleDeclarations text form).control.functions
  procedures : result.procedures = (singleDeclarations text form).control.procedures
  directUses : result.directUses =
    ProcedureDirectUsesNative.selectedUses (formResult budget text form).state

theorem selected_compile {readers budget valid text result}
    (source : FormEquations readers budget valid) (publicResults : PublicContracts (readers.bind budget) text result)
    (accepted : result.accepts = true) :
    ∃ form, CompileSelection budget text result form := by
  have forms := funext (source.readForm text)
  have accepts := publicResults.accepts.symm.trans accepted
  change Outer.memberBody.eval (readers.bind budget) text = true at accepts
  simp only [Outer.memberBody, Outer.MembershipBody.eval, FormReaders.bind, forms, Bool.and_true] at accepts
  obtain ⟨form, _, positive⟩ := memberForm (budget := budget) (text := text) accepts
  obtain ⟨_, args, assigned, output⟩ := selectedFlags positive
  have a := publicResults.arguments
  have b := publicResults.assigned
  have c := publicResults.output
  simp only [Outer.argumentsBody, Outer.assignmentBody, Outer.outputBody, Outer.MembershipBody.eval,
    Outer.Flag.eval, FormReaders.bind, forms] at a b c
  have f := publicResults.functions
  have p := publicResults.procedures
  change result.functions = metadataSelector.eval .functions readers.formResult text at f
  change result.procedures = metadataSelector.eval .procedures readers.formResult text at p
  have funcs : result.functions = metadataSelector.eval .functions (formResult budget) text := by
    simpa only [MetadataSelector.eval, forms] using f
  have procs : result.procedures = metadataSelector.eval .procedures (formResult budget) text := by
    simpa only [MetadataSelector.eval, forms] using p
  obtain ⟨_, entered⟩ := readEntry positive
  have tables := (sourceFooter (entered ▸ positive))
  rw [← entered] at tables
  obtain ⟨functions, procedures⟩ := tables.tables
  have uses : result.directUses = ProcedureDirectUsesNative.select (formResult budget) text := by
    have same : readers.formResult = formResult budget :=
      funext (fun original => funext (source.readForm original))
    exact publicResults.directUses.trans (congrArg (fun read => ProcedureDirectUsesNative.select read text) same)
  exact ⟨form, positive, fun _ other => uniqueForm other positive, acceptedContext positive,
    a.trans args, b.trans assigned, c.trans output,
    funcs.trans ((metadata_selected .functions positive).trans functions),
    procs.trans ((metadata_selected .procedures positive).trans procedures),
    uses.trans (direct_uses_selected positive)⟩

/-- The public selectors, original source reading and execution for every
process argument on the same single-unit Main. -/
def CompileExecution (budget : Source → Bool) (text : Source) (result : PublicResults) : Prop :=
    ∃ form, CompileSelection budget text result form ∧
    ∀ raw : Arguments.Runtime.Arguments,
      let file := OriginalFile.single text
      let read := singleDeclarations text form
      let entry := start text form
      let out := mainScan file .ordinary entry {}
      Completed text entry out (formResult budget text form) ∧
        ∃ option final rows checks code stores answer,
          ChosenArgument text (headerScan text form).state form.hasArguments option ∧
          result.functions = final.parser.functions ∧ result.procedures = final.parser.procedures ∧
          AtBegin (originalMain file [] .empty {} option {}) (sourceMainInputs [] option raw) emptyFacts
            (freshStores emptyFrame) read final rows checks [] ∧
          Executed file entry {} (sourceMainInputs [] option raw) (freshStores emptyFrame) rows checks
            ⟨final.functions, final.procedures, .empty⟩ out code stores answer

/-- For every process invocation of an admitted single-file output program,
Compile's selectors identify the unique original Main whose declarations,
checks and executed body use the original argument, callable tables and stores. -/
theorem accepted_compile {readers budget valid text result}
    (source : FormEquations readers budget valid) (publicResults : PublicContracts (readers.bind budget) text result)
    (accepted : result.accepts = true) :
    CompileExecution budget text result := by
  obtain ⟨form, selected⟩ := selected_compile source publicResults accepted
  refine ⟨form, selected, ?_⟩
  intro raw
  obtain ⟨_, _, _, done, option, final, rows, checks, code, stores, answer, chosen, beginning, ran⟩ :=
    formExecution raw selected.accepted
  have functions := congrArg (fun s : State => s.control.functions) beginning.physical
  have procedures := congrArg (fun s : State => s.control.procedures) beginning.physical
  exact ⟨done, option, final, rows, checks, code, stores, answer, chosen,
    selected.functions.trans functions.symm, selected.procedures.trans procedures.symm, beginning, ran⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
