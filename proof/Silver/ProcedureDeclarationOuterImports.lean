module

public import Silver.ProcedureDeclarationOuterNative

@[expose] public section

namespace Silver.Compose.ProcedureDeclarationNative

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
set_option backward.dsimp.instances true

structure DeclarationLexical (calls : Calls) (text : Source) (state : ParserState) : Prop where
  start : calls .take text state.position (.fixed "procedure" true) = fixedAfter text state.position "procedure" true
  first : let p := declarationParts modelCalls text state
    calls .skip text p.start = p.first
  after : let p := declarationParts modelCalls text state
    calls .nameAfter text p.first = p.after
  opening : let p := declarationParts modelCalls text state
    calls .take text p.after (.fixed "(" false) = p.opening

theorem declaration_parts_imports (calls : Calls) (text : Source) (state : ParserState)
    (imports : DeclarationLexical calls text state) :
    declarationParts calls text state = declarationParts modelCalls text state := by
  dsimp only [declarationParts]
  rw (transparency := .default) [imports.start, imports.first, imports.after, imports.opening]
  rfl

structure DeclarationTailImports (calls : Calls) (text : Source) (state : ParserState) (arguments : Bool)
    (parts : DeclarationParts) : Prop where
  initial : declarationInitial calls text state parts = declarationInitial modelCalls text state parts
  parameters : let initial := declarationInitial modelCalls text state parts
    parts.opening ≠ 0 → calls .procedureParameters text initial arguments = procedureParametersAt text initial arguments
  isToken : let initial := declarationInitial modelCalls text state parts
    let header := if parts.opening = 0 then initial else procedureParametersAt text initial arguments
    header.position ≠ 0 → calls .take text header.position (.fixed "is" true) = fixedAfter text header.position "is" true
  body : let initial := declarationInitial modelCalls text state parts
    let header := if parts.opening = 0 then initial else procedureParametersAt text initial arguments
    let bodyStart := fixedAfter text header.position "is" true
    header.position ≠ 0 → bodyStart ≠ 0 →
    calls .procedureBody text state {header with position := bodyStart} parts.first parts.after arguments =
      procedureBodyAt text state {header with position := bodyStart} parts.first parts.after arguments

structure DeclarationImports (calls : Calls) (text : Source) (state : ParserState) (arguments : Bool)
    : Prop extends DeclarationLexical calls text state where
  newName : let p := declarationParts modelCalls text state
    calls .newName text state p.first p.after arguments = newNameAllowed text state p.first p.after arguments
  tail : let p := declarationParts modelCalls text state
    declarationRejected modelCalls text state arguments p = false → DeclarationTailImports calls text state arguments p

theorem declaration_imports (calls : Calls) (text : Source) (state : ParserState) (arguments : Bool)
    (imports : DeclarationImports calls text state arguments) :
    procedureDeclarationBody.eval calls (DeclarationInput.locals ⟨text, state, arguments⟩) =
      procedureDeclarationAt text state arguments := by
  have rejectedSame : declarationRejected calls text state arguments (declarationParts modelCalls text state) =
      declarationRejected modelCalls text state arguments (declarationParts modelCalls text state) := by
    unfold declarationRejected
    rw [imports.newName]
    rfl
  rw [declaration_denotation, ← declaration_model_equation]
  unfold declarationEquation
  have modelParameters : modelCalls .procedureParameters = procedureParametersAt := rfl
  have modelBody : modelCalls .procedureBody = procedureBodyAt := rfl
  have modelTake : modelCalls .take = tokenAfter := rfl
  simp only [modelParameters, modelBody, modelTake]
  rw [declaration_parts_imports calls text state imports.toDeclarationLexical, rejectedSame]
  cases rejected : declarationRejected modelCalls text state arguments (declarationParts modelCalls text state) with
  | true => simp only [↓reduceIte]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have tail := imports.tail rejected
      rw [tail.initial]
      let p := declarationParts modelCalls text state
      let initial := declarationInitial modelCalls text state p
      let header := if p.opening = 0 then initial else procedureParametersAt text initial arguments
      have same : (if p.opening = 0 then initial else calls .procedureParameters text initial arguments) = header := by
        by_cases bare : p.opening = 0
        · simp only [header, ite_eq_left bare]
        · simp only [header, ite_eq_right bare]
          exact tail.parameters bare
      rw [same]
      change (if header.position = 0 then invalidState else
          let start := calls .take text header.position (.fixed "is" true)
          if start = 0 then invalidState else
            calls .procedureBody text state {header with position := start} p.first p.after arguments) =
        (if header.position = 0 then invalidState else
          let start := fixedAfter text header.position "is" true
          if start = 0 then invalidState else
            procedureBodyAt text state {header with position := start} p.first p.after arguments)
      by_cases headerZero : header.position = 0
      · simp only [ite_eq_left headerZero]
      · simp only [ite_eq_right headerZero]
        have token : calls .take text header.position (.fixed "is" true) =
            fixedAfter text header.position "is" true := tail.isToken headerZero
        rw [token]
        by_cases rejectedBody : fixedAfter text header.position "is" true = 0
        · simp only [ite_eq_left rejectedBody]
        · simp only [ite_eq_right rejectedBody]
          exact tail.body headerZero rejectedBody

end Silver.Compose.ProcedureDeclarationNative
