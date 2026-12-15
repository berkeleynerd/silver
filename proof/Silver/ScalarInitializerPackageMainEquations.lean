module

public import Silver.ScalarInitializerPackageMainSyntax

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageMain
open Compose Predicate ApplicationPackages ApplicationNative ApplicationPackageMain ApplicationPackageMain.Native
open ApplicationAdmission (AnalysisResult invalidAnalysis)
open Occurrence

set_option backward.dsimp.instances true

def optionalFrame (calls : ApplicationPackageMain.Calls) (text : Source) (before : ParserState) (enabled : Bool) : ParserState :=
  if enabled then
    let bound := calls.argumentAt text before
    if bound.position ≠ 0 then bound else before
  else before

/-- Failure of the optional argument declaration preserves the complete
imported frame, including effects and callable metadata. -/
theorem optionalFrame_failed {calls : ApplicationPackageMain.Calls} {text : Source}
    {before : ParserState} (failed : (calls.argumentAt text before).position = 0) (enabled : Bool) :
    optionalFrame calls text before enabled = before := by
  cases enabled <;> simp [optionalFrame, failed]

def argumentFrame (calls : Calls) (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata) : ParserState :=
  let text := textOf sources
  let initial := calls.helpers.importedFrame text exports info (mainStart calls.helpers sources info)
  optionalFrame calls.helpers text initial (contextClauses calls.helpers sources info).argumentsWith

def declared (calls : Calls) (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata) : ParserState :=
  let frame := argumentFrame calls sources exports info
  calls.readDeclarations (textOf sources) frame (decide (frame.dynamicFirst ≠ 0)) info

def entered (calls : Calls) (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata) : ParserState :=
  let frame := declared calls sources exports info
  {frame with position := calls.helpers.takeToken (textOf sources) frame.position (.word "begin")}

def scanned (calls : Calls) (text : Source) (info : PackageBindings.Metadata) (frame : ParserState) : ApplicationScan :=
  let scan : ScanResult := ⟨frame, frame.assignedInFunctions, false⟩
  calls.applicationTail text (calls.helpers.contextOf scan) (applicationOf (calls.helpers.bodyOf scan))
    .endOnly true (mainCatalog frame info) frame.procedures

def ending (calls : Calls) (text : Source) (result : ApplicationScan) : Nat :=
  calls.helpers.takeToken text (calls.helpers.takeToken text (calls.helpers.takeToken text result.scan.position (.word "end")) (.word "main")) (.symbol ";")

/-- The footer returns all fields of the incoming package metadata, replacing
only the source-selected Main name, acquisition flag and complete direct-callee
union. The declaration span is retained even when no protected object selects it. -/
def acceptedResult (info : PackageBindings.Metadata) (declaration : PackageBindings.NameSpan) (frame : ParserState) (loaded : Bool) (out : ApplicationScan) : AnalysisResult :=
  let owner := frame.directUses.union out.completedEffects.directUses
  {accepted := true, packageInfo := {info with
     mainName := if info.protectedObject = {} then info.mainName else declaration
     mainAcquiresProtected := out.acquiresProtected
     mainDirectCallees := PackageBindings.unionCallees frame.directCallees out.directCallees},
   mainFunctions := frame.functions, mainProcedures := frame.procedures,
   usesArguments := decide (frame.dynamicFirst ≠ 0), mainDirectUses := ProcedureBindings.unitUses owner frame.procedures,
   mainOwnDirectUses := owner, mainIOLoaded := loaded, usesAssignment := out.scan.assigned, usesOutput := out.scan.output}

def finish (calls : Calls) (text : Source) (info : PackageBindings.Metadata) (declaration : PackageBindings.NameSpan) (frame : ParserState) (loaded : Bool)
    (result : ApplicationScan) : AnalysisResult :=
  let after := ending calls text result
  if ((((decide (after = 0) || decide (calls.helpers.skipAt text after ≠ text.length + 1)) || result.scan.outputOnInvalid) ||
      !calls.helpers.completed result.scan.facts.path) || (decide (frame.dynamicFirst = 0) && result.scan.calledUses.requiresArguments))
    then invalidAnalysis else acceptedResult info declaration frame loaded result

def result (calls : Calls) (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata) : AnalysisResult :=
  let text := textOf sources
  let ctx := contextClauses calls.helpers sources info
  if !calls.helpers.samePackageSpelling text info (calls.helpers.importedPackage (sources.unitSource .mainBody)) || decide (ctx.after = 0) then invalidAnalysis
  else if decide (mainStart calls.helpers sources info = 0) then invalidAnalysis
  else if decide ((argumentFrame calls sources exports info).position = 0) then invalidAnalysis
  else if decide ((entered calls sources exports info).position = 0) then invalidAnalysis
  else finish calls text info (mainDeclaration calls.helpers sources info) (entered calls sources exports info) (ctx.ioWith || ctx.argumentsWith)
    (scanned calls text info (entered calls sources exports info))

private theorem body_eval (calls : Calls) (locals : Locals) :
    runBody calls locals =
      finish calls (locals .source "text") (locals .metadata "info") (locals .nameSpan "declaration") (locals .state "frame")
        ((locals .contextClauses "context_clauses").ioWith || (locals .contextClauses "context_clauses").argumentsWith)
        (scanned calls (locals .source "text") (locals .metadata "info") (locals .state "frame")) := by rfl

def afterRead (calls : Calls) (text : Source) (info : PackageBindings.Metadata) (declaration : PackageBindings.NameSpan) (before : ParserState) (context : Names.Context) : AnalysisResult :=
  let parsed := calls.readDeclarations text before (decide (before.dynamicFirst ≠ 0)) info
  let frame := {parsed with position := calls.helpers.takeToken text parsed.position (.word "begin")}
  if decide (frame.position = 0) then invalidAnalysis else finish calls text info declaration frame (context.ioWith || context.argumentsWith) (scanned calls text info frame)

attribute [local irreducible] footer bodyInputs finish scanned

private theorem begin_eval (calls : Calls) (locals : Locals) :
    runRead calls locals =
      afterRead calls (locals .source "text") (locals .metadata "info") (locals .nameSpan "declaration") (locals .state "frame") (locals .contextClauses "context_clauses") := by
  simp only [runRead, beginToken, Native.Command.list, List.foldr, Native.Command.eval, body_eval]
  rfl

private def afterArgument (calls : Calls) (text : Source) (info : PackageBindings.Metadata) (declaration : PackageBindings.NameSpan) (before : ParserState) (context : Names.Context) : AnalysisResult :=
  let arg := optionalFrame calls.helpers text before context.argumentsWith
  if decide (arg.position = 0) then invalidAnalysis else afterRead calls text info declaration arg context

private theorem argument_eval (calls : Calls) (locals : Locals) :
    optionalArgument.eval (modelFunctions calls.helpers) locals (runRead calls) =
      afterArgument calls (locals .source "text") (locals .metadata "info") (locals .nameSpan "declaration") (locals .state "frame")
        (locals .contextClauses "context_clauses") := by
  simp only [optionalArgument, Native.Command.list, List.foldr, Native.Command.eval, begin_eval,
    List.foldl_cons, List.foldl_nil, Native.Declaration.eval, Native.Declaration.restore]
  dsimp only [Native.Location.set, Native.Location.expression, Expr.eval, modelFunctions, Field.get,
    Native.LocalType.type, Locals.set, sourceText, frame, contextClausesValue, argumentsWith, afterArgument, optionalFrame]
  cases flag : (locals .contextClauses "context_clauses").argumentsWith <;>
    simp only [reduceCtorEq, String.reduceEq, Bool.false_eq_true, decide_eq_true_eq, ↓reduceIte, ↓reduceDIte]
  by_cases empty : (calls.helpers.argumentAt (locals .source "text") (locals .state "frame")).position = 0 <;>
    simp [empty]

/-- Evaluation quantifies over the original uninitialized locals. Both calls
read their arguments from the live frame at their own source location. -/
theorem eval_result (calls : Calls) (locals : Locals) : eval calls locals =
    result calls (locals .bundle "sources") (locals .state "exports") (locals .metadata "info") := by
  simp only [eval, mainDeclarations_eval, header, startHeader, Native.Command.list, List.foldr, Native.Command.eval, argument_eval]
  rfl

theorem entry_of_acceptance {calls sources exports info} (accepted : (result calls sources exports info).accepted = true) :
    (argumentFrame calls sources exports info).position ≠ 0 ∧ (entered calls sources exports info).position ≠ 0 := by
  unfold result at accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  split at accepted
  · contradiction
  split at accepted
  · contradiction
  rename_i argument
  split at accepted
  · contradiction
  rename_i body
  exact ⟨fun h => argument (decide_eq_true h), fun h => body (decide_eq_true h)⟩

end Silver.ScalarFunctions.Initializers.PackageMain
