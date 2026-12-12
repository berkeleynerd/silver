module

public import Silver.ProcedureDeclarationHeaderMeaning
public import Silver.ScalarExpressionFunctionSource
public import Silver.ScalarInitializerSourceFrameEntry

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer Compose ExpressionFunctions

/-- Both body readers construct their local frame before any actual is bound.
The header parser contributes formal names, including names that hide a call. -/
inductive ClosedHeaderAt (text : Source) (outer : ParserState) (arguments : Bool) : Bool → ParserState → Prop
  | function : (functionHeaderParameters text outer arguments).position ≠ 0 →
      ClosedHeaderAt text outer arguments false (functionHeaderFrame text outer arguments)
  | procedure : (procedureHeaderParameters text outer arguments).position ≠ 0 →
      ClosedHeaderAt text outer arguments true (procedureHeaderFrame text outer arguments)

theorem ClosedHeaderAt.entry {file : OriginalFile} {outer arguments proc frame}
    (header : ClosedHeaderAt file.prefixBytes outer arguments proc frame)
    (valid : Expressions.ValidState file.prefixBytes outer) :
    frame.position ≤ file.prefixBytes.length + 1 ∧ StoredPrefix file closedContext frame emptyFacts := by
  cases header with
  | function parsed =>
    have fields := parametersAt_fields parsed
    constructor
    · exact fixedAfter_result_bound _ _ "is" true (by decide)
    · change StoredPrefix _ _ {parametersAt _ _ _ with position := _} _
      rw [fields]
      exact StoredPrefix.empty rfl rfl rfl rfl rfl valid.arrayTypes valid.2.2.2.2.2.2.2.1 rfl rfl
  | procedure parsed =>
    have fields := procedureHeaderParameters_fields parsed
    constructor
    · exact fixedAfter_result_bound _ _ "is" true (by decide)
    · change StoredPrefix _ _ {procedureHeaderParameters _ _ _ with position := _} _
      rw [fields]
      exact StoredPrefix.empty rfl rfl rfl rfl rfl valid.arrayTypes valid.2.2.2.2.2.2.2.1 rfl rfl

def closedObjectScope (frame : ParserState) (procedureBody : Bool) (prior : Prefix) : Scope :=
  let catalog : Visibility.Catalog := if procedureBody then
    let first := frame.firstProcedureParameter
    let last := frame.procedures.parameters.length
    let count := if 0 < first ∧ first ≤ last then last - first + 1 else 0
    {role := .closedLocal
     locals := frame.functions
     library := {}
     subtypes := frame.subtypeNames
     formals := (List.range' first count).map fun i =>
       let formal := ProcedureBindings.parameter frame.procedures i
       ⟨formal.first, formal.after⟩
     allowsProtectedCalls := false}
  else ExpressionFunctions.localCatalog frame
  ⟨localLayout, catalog, fun _ => prior.closed, []⟩

/-- The initializer loop for either original closed header starts from fresh
stores on every call, masks the complete formal window, and can select only
already completed local functions. The following parameter-binding operation
receives the control state and snapshots at the written begin. -/
theorem closedHeader_execution {file : OriginalFile} {outer arguments proc frame}
    (header : ClosedHeaderAt file.prefixBytes outer arguments proc frame)
    (valid : Expressions.ValidState file.prefixBytes outer) (first : file.first ≤ frame.position)
    (prior : Prefix) {schema : StateSchema} (safe : prior.Valid schema)
    (readers : ParserState → Facts → StoredReaders file) {result}
    (original : let s := closedObjectScope frame proc prior
      ∀ {state before r}, StoredPrefix file closedContext state before →
        StoredObject.ReadBy file arguments state before closedContext s (readers state before) r →
        r.Original file state (s.caller closedContext before) (readers state before))
    (read : readStoredObjects .closedLocal file arguments closedContext (closedObjectScope frame proc prior)
      readers frame emptyFacts = some result) :
    fixedAfter file.prefixBytes result.control.position "begin" true ≠ 0 ∧
      Formed closedContext emptyFacts result.rows ∧
      checkDeclarations closedContext emptyFacts result.rows = some result.facts ∧
      StoredPrefix file closedContext result.control result.facts ∧
      ∃ out, executeDeclarations closedInputs (freshStores emptyFrame) result.rows = some out ∧
        result.facts.Fits closedInputs out ∧ Extends emptyFacts (freshStores emptyFrame) result.facts out ∧
        Trace closedContext closedInputs emptyFacts (freshStores emptyFrame) result.rows result.facts out := by
  let s := closedObjectScope frame proc prior
  have bodies : EarlierBodiesReady closedContext.schema s.earlier := by
    refine ⟨fun _ _ _ => rfl, ?_⟩
    intro _ _ id body selected allowed
    exact Prefix.closed_sound safe (id := id) selected allowed
  have source := readStoredObjects_source read
  obtain ⟨bounded, seed⟩ := header.entry valid
  exact ⟨source.beginToken.2, source.execute rfl bodies original first bounded seed closedInputs_fit (emptyFacts_fits _)⟩

end Silver.ScalarFunctions.Initializers
