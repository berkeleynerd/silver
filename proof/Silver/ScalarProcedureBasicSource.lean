module

public import Silver.ProcedureContextOperations
public import Silver.PredicateBasicExpressions
public import Silver.ApplicationNativeGuards

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Basic
open Compose Predicate SourceBridge

def callTokens (operation : List String) : List String :=
  BasicNative.call "call_after" [["text"], ["context"], ["result", ".", "position"], operation]

def operationTokens (operation : Names.Operation) : List String :=
  (Compose.Expressions.Expr.operation operation).render

/-- The native declare block names the first lookup and the alternative
operation selected when its cursor is zero. -/
structure OutputChoice where
  first : Names.Operation
  alternative : Names.Operation

def outputs : OutputChoice := ⟨.output, .partialOutput⟩

/-- The two Ada disjunction spellings and the written parentheses remain
distinct in the renderer. The operands are total, side-effect-free tests. -/
inductive Guard
  | null | impure | hasArguments | procedureEffects | operation (op : Names.Operation)
  | scalar | arrayTarget | booleanArray | boolean
  | group (value : Guard) | either (left right : Guard)
  | orElse (left right : Guard) | andThen (left right : Guard)

def Guard.output : Guard :=
  .andThen (.group (.either .impure .procedureEffects))
    (.group (.orElse (.operation outputs.first) (.operation outputs.alternative)))

def Guard.reject : Guard :=
  .andThen (.group (.either .hasArguments .procedureEffects)) (.operation .reject)

def Guard.array : Guard := .andThen .impure .arrayTarget

def Guard.eval (text : Source) (ctx : ParseContext) (scan : BodyScan) : Guard → Bool
  | .null => decide (fixedAfter text scan.position "null" true ≠ 0)
  | .impure => !ctx.pure
  | .hasArguments => ctx.hasArguments
  | .procedureEffects => ctx.procedureEffects
  | .operation op => decide (ctx.callAfter text scan.position op ≠ 0)
  | .scalar => decide (scalarTarget text ctx scan.position ≠ 0)
  | .arrayTarget => decide (Predicate.arrayTarget text ctx scan.position ≠ 0)
  | .booleanArray => (ArrayBindings.binding ctx.arrayNames (Predicate.arrayTarget text ctx scan.position)).isBoolean
  | .boolean => decide (booleanTarget text ctx scan.position ≠ 0)
  | .group value => value.eval text ctx scan
  | .either left right | .orElse left right => left.eval text ctx scan || right.eval text ctx scan
  | .andThen left right => left.eval text ctx scan && right.eval text ctx scan

def Guard.render : Guard → List String
  | .null => (BasicNative.Test.present (.word "null")).render
  | .impure => BasicNative.Test.impure.render
  | .hasArguments => BasicNative.Test.hasArguments.render
  | .procedureEffects => ["context", ".", "procedure_effects"]
  | .operation op => callTokens (operationTokens op) ++ ["/=", "0"]
  | .scalar => BasicNative.Test.scalarTarget.render
  | .arrayTarget => BasicNative.Test.arrayTarget.render
  | .booleanArray => BasicNative.Test.booleanArrayTarget.render
  | .boolean => BasicNative.Test.booleanTarget.render
  | .group value => ["("] ++ value.render ++ [")"]
  | .either left right => left.render ++ ["or"] ++ right.render
  | .orElse left right => left.render ++ ["or", "else"] ++ right.render
  | .andThen left right => left.render ++ ["and", "then"] ++ right.render

/-- Preserve the written operator categories in the shared Ada grammar.
The fixed leaves contain only bound parameter fields, calls and relations;
their exact tokens and meanings remain in render/eval above. -/
def Guard.expression : Guard → ApplicationNative.Expr (fun _ => Empty) .truth
  | .null | .hasArguments | .operation _ | .scalar | .arrayTarget | .boolean => .ne (.number 1) (.number 0)
  | .impure => .not (.truth true)
  | .procedureEffects | .booleanArray => .truth true
  | .group value => .group value.expression
  | .either left right => .eagerOr left.expression right.expression
  | .orElse left right => .orElse left.expression right.expression
  | .andThen left right => .andThen left.expression right.expression

def Guard.wellFormed (test : Guard) : Bool :=
  test.expression.wellFormedRoot (fun symbol => nomatch symbol)

theorem guard_precedence_controls :
    (Guard.orElse .null (.andThen .hasArguments .procedureEffects)).wellFormed = false ∧
    (Guard.orElse .null (.orElse .hasArguments .procedureEffects)).wellFormed = false ∧
    (Guard.either (.orElse .null .hasArguments) .procedureEffects).wellFormed = false ∧
    (Guard.orElse .null (.group (.andThen .hasArguments .procedureEffects))).wellFormed = true ∧
    (Guard.orElse (.orElse .null .hasArguments) .procedureEffects).wellFormed = true ∧
    (Guard.group (.orElse .null (.andThen .hasArguments .procedureEffects))).wellFormed = false := by
  decide +kernel

def lineAfter (text : Source) (ctx : ParseContext) (scan : BodyScan) : Nat :=
  ctx.callAfter text scan.position outputs.first

def outputOperation (line : Nat) : Names.Operation :=
  if line ≠ 0 then outputs.first else outputs.alternative

/-- The shared output branch looks up Put_Line first. When that cursor is
zero, it resolves Put at the same original position and records its operation. -/
def outputHead (text : Source) (ctx : ParseContext) (scan : BodyScan) : BodyScan :=
  let line := lineAfter text ctx scan
  let op := outputOperation line
  {scan with
    position := if line ≠ 0 then line else ctx.callAfter text scan.position op
    directUses := scan.directUses.set op true}

theorem outputHead_range {text : Source} {ctx : ParseContext} {scan : BodyScan}
    (bound : scan.position ≤ text.length + 1) (present : (outputHead text ctx scan).position ≠ 0) :
    scan.position < (outputHead text ctx scan).position ∧ (outputHead text ctx scan).position ≤ text.length + 1 := by
  by_cases line : lineAfter text ctx scan ≠ 0
  · simp only [outputHead, ite_eq_left line]
    change scan.position < ctx.callAfter text scan.position outputs.first ∧
      ctx.callAfter text scan.position outputs.first ≤ text.length + 1
    exact (ctx.callAfter_range text scan.position outputs.first {} bound).resolve_left line
  · have alternative : ctx.callAfter text scan.position (outputOperation (lineAfter text ctx scan)) ≠ 0 := by
      simpa only [outputHead, ite_eq_right line] using present
    simpa only [outputHead, ite_eq_right line] using
      (ctx.callAfter_range text scan.position _ {} bound).resolve_left alternative

def outputHeadTokens : List String :=
  expectedTokens "declare Line : constant Literal_Position :=" ++ callTokens (operationTokens outputs.first) ++
  expectedTokens "; Operation : constant Names.Operation_Kind := (if Line /= 0 then" ++
  operationTokens outputs.first ++ ["else"] ++ operationTokens outputs.alternative ++
  expectedTokens "); begin Result.Position := (if Line /= 0 then Line else" ++ callTokens ["operation"] ++
  expectedTokens "); Result.Direct_Uses (Operation) := True; end;"

def invalidOutputTokens := expectedTokens
  "Result.Output_On_Invalid := Result.Output_On_Invalid or Result.Facts.Path.Invalid_Reachable;"

inductive RejectCommand | advance (operation : Names.Operation) | use (operation : Names.Operation) | rejected

def rejectCommands : List RejectCommand := [.advance .reject, .use .reject, .rejected]

def RejectCommand.render : RejectCommand → List String
  | .advance op => expectedTokens "Result.Position :=" ++ callTokens (operationTokens op) ++ [";"]
  | .use op => expectedTokens "Result.Direct_Uses (" ++ operationTokens op ++ expectedTokens ") := True;"
  | .rejected => expectedTokens "Result.Facts.Path := Paths.Rejected (Result.Facts.Path);"

def rejectTokens : List String := rejectCommands.flatMap RejectCommand.render

def RejectCommand.run (text : Source) (ctx : ParseContext) (scan : BodyScan) : RejectCommand → BodyScan
  | .advance op => {scan with position := ctx.callAfter text scan.position op}
  | .use op => {scan with directUses := scan.directUses.set op true}
  | .rejected => {scan with facts := {scan.facts with path := scan.facts.path.reject}}

def rejectScan (text : Source) (ctx : ParseContext) (scan : BodyScan) : BodyScan :=
  rejectCommands.foldl (RejectCommand.run text ctx) scan

def kind (text : Source) (ctx : ParseContext) (scan : BodyScan) : BasicKind :=
  let selected := Guard.eval text ctx scan
  if selected .null then .null
  else if selected .output then if lineAfter text ctx scan ≠ 0 then .output else .put
  else if selected .reject then .reject
  else if selected .scalar then .scalarAssignment
  else if selected .array then if selected .booleanArray then .booleanArrayAssignment else .arrayAssignment
  else if selected .boolean then .booleanAssignment
  else .assignment

end Silver.ScalarFunctions.Occurrence.Mixed.Basic
