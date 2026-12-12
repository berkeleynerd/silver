module

public import Silver.ApplicationPackageMainEquations
public import Silver.ProcedureCompletedEffects

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageMain
open ApplicationNative ApplicationPackageMain.Native SourceBridge

/-- The native body scanner represents its scalar read effect in the same
result as its control and call effects. Completed_Effects sees that whole
result, including a validity read in a nested scalar expression. -/
inductive Uses
  | frame | completed | called | owner
  | union (left right : Uses)
  | unit (direct : Uses)

def Uses.eval (locals : Locals) (owner : Names.OperationSet) : Uses → Names.OperationSet
  | .frame => (locals .state "frame").directUses
  | .completed => (locals .appScan "result").completedEffects.directUses
  | .called => (locals .appScan "result").scan.calledUses
  | .owner => owner
  | .union left right => (left.eval locals owner).union (right.eval locals owner)
  | .unit direct => ProcedureBindings.unitUses (direct.eval locals owner) (locals .state "frame").procedures

def Uses.render : Uses → List String
  | .frame => expectedTokens "Frame.Direct_Uses"
  | .completed => expectedTokens "Completed_Effects (Result.Scan).Direct_Uses"
  | .called => expectedTokens "Result.Scan.Called_Uses"
  | .owner => ["owner_uses"]
  | .union left right => expectedTokens "Names.Union (" ++ left.render ++ [","] ++ right.render ++ [")"]
  | .unit direct => expectedTokens "Procedures.Unit_Uses (" ++ direct.render ++ expectedTokens ", Frame.Procedures)"

def Uses.scoped (scope : Scope) (hasOwner : Bool) : Uses → Bool
  | .frame => scope.contains .state "frame"
  | .completed | .called => scope.contains .appScan "result"
  | .owner => hasOwner
  | .union a b => a.scoped scope hasOwner && b.scoped scope hasOwner
  | .unit a => a.scoped scope hasOwner && scope.contains .state "frame"

inductive FooterTest
  | value (term : Expr Fn .truth)
  | possibleOutput | ioWith
  | requires (uses : Uses)
  | group (test : FooterTest)
  | andThen (left right : FooterTest)
  | orElse (left right : FooterTest)
  | either (left right : FooterTest)

def FooterTest.eval (calls : ApplicationPackageMain.Calls) (locals : Locals) (owner : Names.OperationSet) : FooterTest → Bool
  | .value term => term.eval (modelFunctions calls) locals
  | .possibleOutput => (locals .appScan "result").scan.outputOnInvalid
  | .ioWith => (locals .contextClauses "context_clauses").ioWith
  | .requires uses => (uses.eval locals owner).requiresArguments
  | .group a => a.eval calls locals owner
  | .andThen a b => a.eval calls locals owner && b.eval calls locals owner
  | .orElse a b | .either a b => a.eval calls locals owner || b.eval calls locals owner

def FooterTest.render : FooterTest → List String
  | .value term => term.render functionNames
  | .possibleOutput => expectedTokens "Result.Scan.Output_On_Invalid"
  | .ioWith => expectedTokens "Context_Clauses.IO_With"
  | .requires uses => expectedTokens "Names.Requires_Arguments (" ++ uses.render ++ [")"]
  | .group a => ["("] ++ a.render ++ [")"]
  | .andThen a b => a.render ++ ["and", "then"] ++ b.render
  | .orElse a b => a.render ++ ["or", "else"] ++ b.render
  | .either a b => a.render ++ ["or"] ++ b.render

/-- Use the shared Ada expression grammar for operator precedence and
association. A field selection or function call is a primary, so a Boolean
literal represents that syntax class here. Its actual spelling and value
come from the separate render and eval functions above. -/
def FooterTest.expression : FooterTest → Expr Fn .truth
  | .value term => term
  | .possibleOutput | .ioWith | .requires _ => .truth true
  | .group a => .group a.expression
  | .andThen a b => .andThen a.expression b.expression
  | .orElse a b => .orElse a.expression b.expression
  | .either a b => .eagerOr a.expression b.expression

def FooterTest.wellFormed (test : FooterTest) : Bool :=
  test.expression.wellFormedRoot functionNames

theorem footer_precedence_controls :
    (FooterTest.orElse .ioWith (.andThen .possibleOutput (.requires .called))).wellFormed = false ∧
    (FooterTest.orElse .ioWith (.orElse .possibleOutput (.requires .called))).wellFormed = false ∧
    (FooterTest.either (.orElse .ioWith .possibleOutput) (.requires .called)).wellFormed = false ∧
    (FooterTest.orElse .ioWith (.group (.andThen .possibleOutput (.requires .called)))).wellFormed = true := by
  decide +kernel

def FooterTest.scoped (scope : Scope) : FooterTest → Bool
  | .value term => term.scoped scope
  | .possibleOutput => scope.contains .appScan "result"
  | .ioWith => scope.contains .contextClauses "context_clauses"
  | .requires uses => uses.scoped scope true
  | .group a => a.scoped scope
  | .andThen a b | .orElse a b | .either a b => a.scoped scope && b.scoped scope

structure Footer where
  owner : Uses
  following : Expr Fn .number
  rejected : FooterTest
  arguments : Expr Fn .truth
  direct : Uses
  own : Uses
  loaded : FooterTest

def boundArguments : Expr Fn .truth := .ne (.field .stateDynamicFirst frame) (.number 0)

def footer : Footer :=
  let following : Expr Fn .number := .variable "following"
  let missing : FooterTest := .value (.eq following (.number 0))
  let trailing : FooterTest := .value (.ne (.app (.app (.function .skipAt) sourceText) following) (.add (.sourceLast sourceText) (.number 1)))
  let incomplete : FooterTest := .value (.not (.app (.function .completed) (.field .activeFlowPath (.field .scanFacts (.field .applicationScan result)))))
  let absent : FooterTest := .value (.eq (.field .stateDynamicFirst frame) (.number 0))
  ⟨.union .frame .completed,
    take (take (take (.field .scanPosition (.field .applicationScan result)) (.word "end")) (.word "main")) (.symbol ";"),
    .orElse (.orElse (.orElse (.orElse missing trailing) .possibleOutput) incomplete) (.group (.andThen absent (.requires .called))),
    boundArguments, .unit .owner, .owner, .either .ioWith (.value argumentsWith)⟩

def Footer.renderOwner (f : Footer) : List String :=
  expectedTokens "Owner_Uses : constant Names.Operation_Set :=" ++ f.owner.render ++ [";"]

def Footer.render (f : Footer) : List String :=
  ["following", ":="] ++ f.following.render functionNames ++ [";", "if"] ++ f.rejected.render ++
  expectedTokens "then return Invalid_Analysis; end if; return (Accepted => True, Package_Info => (Info with delta Main_Name => (if Info.Protected_Object = Packages.No_Name then Info.Main_Name else Declaration), Main_Acquires_Protected => Result.Acquires_Protected, Main_Direct_Callees => Packages.Union_Callees (Frame.Direct_Callees, Result.Scan.Reads.Direct_Callees)), Main_Functions => Frame.Functions, Main_Procedures => Frame.Procedures, Uses_Arguments =>" ++
  f.arguments.render functionNames ++ expectedTokens ", Main_Direct_Uses =>" ++ f.direct.render ++
  expectedTokens ", Main_Own_Direct_Uses =>" ++ f.own.render ++ expectedTokens ", Main_IO_Loaded =>" ++ f.loaded.render ++
  expectedTokens ", Uses_Assignment => Result.Scan.Assigned, Uses_Output => Result.Scan.Output);"

def Footer.eval (f : Footer) (calls : ApplicationPackageMain.Calls) (locals : Locals) : ApplicationAdmission.AnalysisResult :=
  let owner := f.owner.eval locals {}
  let reached := locals.set .number "following" (f.following.eval (modelFunctions calls) locals)
  let frame := reached .state "frame"
  let out := reached .appScan "result"
  let scan := out.scan
  let info := reached .metadata "info"
  if f.rejected.eval calls reached owner then ApplicationAdmission.invalidAnalysis else
    {accepted := true, packageInfo := {info with
       mainName := if info.protectedObject = {} then info.mainName else reached .nameSpan "declaration"
       mainAcquiresProtected := out.acquiresProtected
       mainDirectCallees := PackageBindings.unionCallees frame.directCallees out.directCallees},
     mainFunctions := frame.functions, mainProcedures := frame.procedures,
     usesArguments := f.arguments.eval (modelFunctions calls) reached, mainDirectUses := f.direct.eval reached owner,
     mainOwnDirectUses := f.own.eval reached owner, mainIOLoaded := f.loaded.eval calls reached owner,
     usesAssignment := scan.assigned, usesOutput := scan.output}

def Footer.scoped (f : Footer) (scope : Scope) (writable : List String) : Bool :=
  f.owner.scoped scope false && decide ("following" ∈ writable) && scope.contains .number "following" &&
    f.following.wellFormedRoot functionNames && f.following.scoped scope && f.rejected.wellFormed && f.rejected.scoped scope &&
    scope.contains .metadata "info" && scope.contains .nameSpan "declaration" &&
    scope.contains .state "frame" && scope.contains .appScan "result" &&
    f.arguments.wellFormedRoot functionNames && f.arguments.scoped scope && f.direct.scoped scope true &&
    f.own.scoped scope true && f.loaded.wellFormed && f.loaded.scoped scope

end Silver.ScalarFunctions.Initializers.PackageMain
