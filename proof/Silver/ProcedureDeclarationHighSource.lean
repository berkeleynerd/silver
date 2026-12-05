module

public import Silver.ProcedureDeclarationBodyNative
public import Silver.ProcedureDeclarationOuterNative
public import Silver.ComposeBooleanDeclarationSource
public import Silver.ScalarCallProcedureBodyNative

@[expose] public section

namespace Silver.Compose.ProcedureDeclarationNative.HighSourceChecks
open Silver.SourceBridge

/-- The complete Static helper header binds the erased call to its native
contract; native verification still discharges every obligation. -/
def metadataAppendHeader : List String := expectedTokens
  "(Text : String; Environment : Procedures.Metadata; Item : Procedures.Signature) with Ghost => Static, Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Procedures.Valid_Metadata (Text, Environment) and then Environment.Count < Procedures.Max_Procedures and then Item.First > 0 and then Valid_Name_State (Text, Item.First, Item.After) and then (if Item.Count = 0 then Item.Formal_First = 0 else Item.Formal_First in 1 .. Environment.Parameter_Count and then Item.Count <= Environment.Parameter_Count - Item.Formal_First + 1), Post => Procedures.Valid_Metadata (Text, Procedures.Append (Environment, Item))"

/-- Every written input binder must be in scope; guards also enforce the
Ada operator categories and selected-component prefixes. -/
def CheckedTrees : Prop :=
  procedureBodyBody.scoped [(.source, "text"), (.state, "outer"), (.state, "frame"),
    (.number, "first"), (.number, "after"), (.truth, "arguments")] = true ∧
  procedureBodyBody.wellFormed = true ∧
  procedureDeclarationBody.scoped [(.source, "text"), (.state, "state"),
    (.truth, "arguments")] = true ∧
  procedureDeclarationBody.wellFormed = true

theorem checked_trees : CheckedTrees := by
  unfold CheckedTrees
  decide +kernel

/-- Complete native preconditions remain visible beside each body header. -/
def headers : List (String × String × List String) := [
  ("procedure_body_at", ";", ScalarFunctions.Occurrence.Mixed.ProcedureBodyNative.signature ++
    ScalarFunctions.Occurrence.Mixed.ProcedureBodyNative.aspects),
  ("procedure_body_at", "is", ["(", "text", ":", "string", ";", "outer", ",", "frame", ":", "parser_state", ";", "first", ",", "after", ":", "literal_position", ";", "arguments", ":", "boolean", ")", "return", "parser_state"]),
  ("procedure_declaration_at", ";", ["(", "text", ":", "string", ";", "state", ":", "parser_state", ";", "arguments", ":", "boolean", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "procedure_declaration_at", "'", "result", ")", "and", "then", "(", "procedure_declaration_at", "'", "result", ".", "position", "=", "0", "or", "else", "procedure_declaration_at", "'", "result", ".", "position", ">", "state", ".", "position", ")"]),
  ("procedure_declaration_at", "is", ["(", "text", ":", "string", ";", "state", ":", "parser_state", ";", "arguments", ":", "boolean", ")", "return", "parser_state"])]

def ordinary : List (String × List String) := [
  ("procedure_body_at", procedureBodyBody.render ++ ["end", "procedure_body_at", ";"]),
  ("procedure_declaration_at", procedureDeclarationBody.render ++ ["end", "procedure_declaration_at", ";"])]

structure Checked (tokens : List String) : Prop where
  trees : CheckedTrees
  metadataAppend : procedureHeader "lemma_procedure_metadata_append" "is" tokens = some metadataAppendHeader
  headers : ∀ item ∈ headers, functionHeader item.1 item.2.1 tokens = some item.2.2
  ordinary : ∀ item ∈ ordinary,
    BooleanDeclarationNative.SourceChecks.ordinaryFunction item.1 tokens = some item.2

/-- The current procedure body passes its closed catalogue through local
initializers, output-prefix expressions and both statement readers. The older
`Checked` interface above remains conditional and is not attributed to current
source. The outer declaration tree and metadata lemma are unchanged. -/
structure CurrentChecked (tokens : List String) : Prop where
  body : ScalarFunctions.Occurrence.Mixed.ProcedureBodyNative.Checked tokens
  declaration : ScalarFunctions.Occurrence.Mixed.ProcedureBodyNative.DeclarationChecked tokens
  declarationScoped : procedureDeclarationBody.scoped [(.source, "text"), (.state, "state"),
    (.truth, "arguments")] = true
  declarationWellFormed : procedureDeclarationBody.wellFormed = true
  metadataAppend : procedureHeader "lemma_procedure_metadata_append" "is" tokens = some metadataAppendHeader

/-- The selected ghost procedure preserves valid metadata for its entire
signature domain, including an empty formal list and every effect summary. -/
theorem CurrentChecked.metadata_append_contract {tokens : List String} (source : CurrentChecked tokens)
    {text : Source} {environment : ProcedureBindings.Metadata} {item : ProcedureBindings.Signature}
    (valid : ProcedureBindings.ValidMetadata text environment)
    (space : environment.items.length < ProcedureBindings.maxProcedures)
    (positive : 0 < item.first) (name : Names.ValidNameState text item.first item.after)
    (window : if item.count = 0 then item.formalFirst = 0 else
      0 < item.formalFirst ∧ item.formalFirst ≤ environment.parameters.length ∧
        item.count ≤ environment.parameters.length - item.formalFirst + 1) :
    procedureHeader "lemma_procedure_metadata_append" "is" tokens = some metadataAppendHeader ∧
      ProcedureBindings.ValidMetadata text (ProcedureBindings.append environment item) := by
  have span : ProcedureBindings.NameSpan text item.first item.after := by
    rcases name with absent | present
    · exact False.elim ((Nat.ne_of_gt positive) absent.1)
    · exact present
  exact ⟨source.metadataAppend, ProcedureBindings.append_valid valid space ⟨span, window⟩⟩

open ScalarFunctions.Occurrence.Mixed in
/-- The successful physical procedure body calls the lemma and appends this
same signature, carrying the effects from its completed application scan. -/
theorem CurrentChecked.procedure_body_metadata {tokens : List String} (source : CurrentChecked tokens)
    (calls : ProcedureBodyNative.Calls) (input : ProcedureBodyNative.Input)
    (domain : BodyDomain input.text input.outer input.frame input.first input.after)
    (accepted : (ProcedureBodyNative.run calls input).position ≠ 0) :
    let ending := ((ProcedureBodyNative.Frame.initial calls input).bindInputs.prepare calls).ending calls
    let item : ProcedureBindings.Signature := ⟨input.first, input.after, input.frame.firstProcedureParameter,
      procedureFormalCount input.frame, ending.result.completedEffects⟩
    procedureHeader "lemma_procedure_metadata_append" "is" tokens = some metadataAppendHeader ∧
      (ProcedureBodyNative.run calls input).procedures = ProcedureBindings.append input.frame.procedures item ∧
      ProcedureBindings.ValidMetadata input.text (ProcedureBodyNative.run calls input).procedures := by
  let ending := ((ProcedureBodyNative.Frame.initial calls input).bindInputs.prepare calls).ending calls
  let item : ProcedureBindings.Signature := ⟨input.first, input.after, input.frame.firstProcedureParameter,
    procedureFormalCount input.frame, ending.result.completedEffects⟩
  have installed : ProcedureBodyNative.run calls input = ending.install input :=
    (ProcedureBodyNative.accepted accepted).2.2.2.2
  have window : if item.count = 0 then item.formalFirst = 0 else
      0 < item.formalFirst ∧ item.formalFirst ≤ input.frame.procedures.parameters.length ∧
        item.count ≤ input.frame.procedures.parameters.length - item.formalFirst + 1 := by
    by_cases bare : input.frame.firstProcedureParameter = 0
    · simp [item, procedureFormalCount, bare]
    · simp only [item, procedureFormalCount, ite_eq_right bare, Nat.add_one_ne_zero, ↓reduceIte]
      exact ⟨Nat.pos_of_ne_zero bare, domain.lastParameter, Nat.le_refl _⟩
  obtain ⟨header, valid⟩ := source.metadata_append_contract (item := item) domain.frameValid.2.base.procedures
    domain.capacity domain.name.1 (Or.inr domain.name) window
  dsimp only
  rw [installed]
  exact ⟨header, rfl, valid⟩

end Silver.Compose.ProcedureDeclarationNative.HighSourceChecks
