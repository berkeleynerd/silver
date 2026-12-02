module

public import Silver.ScalarInitializerMainDeclarationPath
public import Silver.PredicateOuterReadiness

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Predicate Compose Occurrence Occurrence.Mixed MainWalk ExpressionFunctions

/-- Scan the original Context_Clauses and the nine fixed tokens preceding
both single-file declaration forms. Normalization preserves every source byte. -/
def singleHeader (text : Source) (arguments : Bool) : Nat :=
  let context := Names.contextAfter text arguments
  ApplicationPackageNames.sparkPragmaAfter text (fixedAfter text (fixedAfter text (fixedAfter text context "procedure" true) "main" true) "is" true)

private theorem singleHeader_bound (text : Source) (arguments : Bool) : singleHeader text arguments ≤ text.length + 1 :=
  fixedAfter_result_bound text _ ";" false (by decide)

private theorem singleFrame {bytes : Source} {option : Option Source} {position : Nat}
    (positive : position ≠ 0) (bound : position ≤ bytes.length + 1) :
    SourceFrame (originalMain (.single bytes) [] .empty {} option {}) (singleStart position 1) := by
  let s := singleStart position 1
  have valid : Expressions.ValidState bytes s.parser :=
    Expressions.model_state_position_valid bytes Compose.initialState (OuterReadiness.initial_valid bytes).base position bound
  have catalog : MainCatalog.At bytes {} s.parser s.functions := MainCatalog.entry bytes rfl rfl rfl
    (Prefix.empty_packageSlots _) rfl (Nat.zero_le _)
  exact ⟨⟨valid, catalog, rfl⟩, Nat.pos_of_ne_zero positive, fun _ member _ => by cases member⟩

/-- Both single-file forms use the header cursor and the initial empty native
tables. The successful scanner recovers unused local declarations as well. -/
noncomputable def singleDeclarations (text : Source) (form : Predicate.Form) : State :=
  fromHeader (.single text) [] .empty {} {} form.hasArguments
    (Cursor.state (singleStart (singleHeader text form.hasArguments) 1))

attribute [local irreducible] fromHeader singleHeader

theorem selectSingleDeclarations {text : Source} (textValid : Expressions.ValidText text) (form : Predicate.Form)
    (accepted : (singleDeclarations text form).control.position ≠ 0) :
    let position := singleHeader text form.hasArguments
    ∃ option final rows checks, SelectedDeclarations (.single text) [] .empty {} {}
      (singleStart position 1) form.hasArguments option final rows checks := by
  unfold singleDeclarations at accepted
  let position := singleHeader text form.hasArguments
  let s := singleStart position 1
  have positive : position ≠ 0 := headerPresent (file := .single text) (schema := []) (globals := .empty)
    (bits := {}) (library := {}) (arguments := form.hasArguments) (s := Cursor.state s) accepted
  have schema : Packages.StateSchema.Valid [] := ⟨List.Pairwise.nil, fun _ member => by cases member⟩
  exact selectHeader (file := .single text) (schema := []) (globals := .empty) (bits := {}) (library := {})
    (s := s) True.intro textValid schema form.hasArguments (singleMainStoredPrefix text position 1 [] .empty {})
    (Prefix.empty_valid []) ScalarProcedures.Environment.empty_valid (fun _ => singleFrame positive (singleHeader_bound text _))
    (fun _ => emptyFacts_fits _) accepted

theorem sourceSingle {text : Source} (textValid : Expressions.ValidText text) (form : Predicate.Form)
    (raw : Arguments.Runtime.Arguments) (accepted : (singleDeclarations text form).control.position ≠ 0) :
    let position := singleHeader text form.hasArguments
    ∃ option final rows checks, ChosenArgument text (singleStart position 1).parser form.hasArguments option ∧
      AtBegin (originalMain (.single text) [] .empty {} option {}) (sourceMainInputs [] option raw)
        emptyFacts (freshStores emptyFrame) (singleDeclarations text form) final rows checks [] := by
  obtain ⟨option, final, rows, checks, selected⟩ := selectSingleDeclarations textValid form accepted
  exact ⟨option, final, rows, checks, selected.path.chosen, selected.replay raw (emptyFacts_fits _)⟩

end Silver.ScalarFunctions.Initializers.MainPhysical
