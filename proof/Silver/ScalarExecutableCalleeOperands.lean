module

public import Silver.ScalarInitializerPayloadReadings
public import Silver.ScalarInitializerHeaderConditionBounds

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Compose Predicate Initializers

/-- The three independent fields used by the native relation and validity readers.
Array formals, scalar globals, and the function catalogue remain unrestricted. -/
structure ClosedTextContext (ctx : ParseContext) : Prop where
  pure : ctx.pure = true
  noArguments : ctx.hasArguments = false
  noNames : ctx.names = []

/-- A closed callee operand has no String or Character object bounds.
The validity of the invocation world is a Boolean scalar in an effectful procedure. -/
def ClosedCondition : BooleanOperand → Prop
  | .existing .inputValid | .existing (.booleanLiteral _) | .existing (.booleanName _) => True
  | .existing _ | .textCompare _ => False
  | .call _ | .indexed .. | .scalarCompare .. => True
  | .grouped a | .negated a => ClosedCondition a
  | .eager _ a b | .shortCircuit _ a b => ClosedCondition a ∧ ClosedCondition b

theorem closedCondition {text : Source} {ctx : ParseContext} (frame : ClosedTextContext ctx) {term : BooleanOperand}
    (sites : HeaderConditionSites text ctx term) : ClosedCondition term := by
  induction term with
  | existing c =>
    cases c with
    | inputValid => trivial
    | lengthCompare =>
      obtain ⟨_, found⟩ := sites
      simp [frame.noNames, Bindings.BindingEnvironment.get] at found
    | booleanLiteral | booleanName => trivial
    | _ => exact sites
  | textCompare r =>
    obtain ⟨_, g, kind, model, bodies, facts, p, reading, source, _⟩ := sites
    exact Bool.noConfusion (frame.pure.symm.trans source.1)
  | call | indexed | scalarCompare => trivial
  | grouped _ ih | negated _ ih => exact ih sites
  | eager _ _ _ ihA ihB | shortCircuit _ _ _ ihA ihB => exact ⟨ihA sites.1, ihB sites.2⟩

def ClosedArgument : ExpressionActual → Prop
  | .boolean term => ClosedCondition term
  | .integer _ | .array .. => True

def ClosedInput (input : ReadExpression) : Prop :=
  ClosedArgument input.term ∧ EntriesAt (WrittenArguments ClosedArgument) input.nested

/-- Every Boolean argument retains its own original reading in the exact
native context, including under Integer operations and array component reads. -/
def SourceArgument (text : Source) (ctx : ParseContext) : ExpressionActual → Prop
  | .boolean term => HeaderConditionSites text ctx term
  | .integer _ | .array .. => True

def ExpressionSites (file : OriginalFile) (ctx : ParseContext) (v : ReadExpression) : Prop :=
  SourceArgument file.prefixBytes ctx v.term ∧ EntriesAt (WrittenArguments (SourceArgument file.prefixBytes ctx)) v.nested

theorem SourceArgument.header {text ctx a} (site : SourceArgument text ctx a) : HeaderArgument text ctx.names a := by
  cases a with
  | boolean term => exact ⟨ctx, rfl, site⟩
  | integer | array => trivial

theorem SourceArgument.closed {text ctx a} (site : SourceArgument text ctx a) (frame : ClosedTextContext ctx) :
    ClosedArgument a := by
  cases a with
  | boolean => exact closedCondition frame site
  | integer | array => trivial

theorem ExpressionSites.headers {file ctx v} (sites : ExpressionSites file ctx v) :
    EntriesAt (HeaderEntry file.prefixBytes ctx.names) v.nested :=
  fun e hit a member => (sites.2 e hit a member).header

theorem ExpressionSites.closed {file ctx v} (sites : ExpressionSites file ctx v) (frame : ClosedTextContext ctx) : ClosedInput v :=
  ⟨sites.1.closed frame, fun e hit a member => (sites.2 e hit a member).closed frame⟩

theorem sourceArguments {file : OriginalFile} {ctx catalog mask model bodies} :
    let r := reachedSource file ctx catalog mask model bodies (initializerLengths file.prefixBytes ctx)
    (∀ mode f, EntryGrammar (WrittenArguments (SourceArgument file.prefixBytes ctx)) (r.integer mode f)) ∧
    (∀ mode, ConditionEntries (WrittenArguments (SourceArgument file.prefixBytes ctx)) (r.condition mode)) :=
  depthEntries file ctx catalog mask model bodies (file.prefixBytes.length + 2)
    (fun _ => trivial) (fun _ _ => trivial) (fun _ sites => sites)

/-- For a closed operand both String-bound judgments hold for every backing
store and runtime. Nested actuals have the same guarantee at their own spans. -/
theorem ClosedCondition.bounds {term : BooleanOperand} (closed : ClosedCondition term)
    (names store eval state) : term.HeaderBounds names store eval state := by
  induction term with
  | existing c => cases c <;> first | exact ⟨trivial, trivial⟩ | contradiction
  | textCompare => contradiction
  | call | indexed | scalarCompare => trivial
  | grouped _ ih | negated _ ih => exact ih closed
  | eager _ _ _ ihA ihB => exact ⟨ihA closed.1, ihB closed.2⟩
  | shortCircuit _ _ _ ihA ihB => exact ⟨ihA closed.1, fun _ => ihB closed.2⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Executable
