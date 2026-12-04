module

public import Silver.ScalarInitializerPackageMainSyntax

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageMain
open Compose Predicate ApplicationPackages ApplicationNative ApplicationPackageMain ApplicationPackageMain.Native
open ApplicationAdmission (AnalysisResult invalidAnalysis)
open Occurrence

set_option backward.dsimp.instances true

def declared (calls : Calls) (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata) : ParserState :=
  calls.readDeclarations (textOf sources) (argumentFrame calls.helpers sources exports info) (contextClauses calls.helpers sources info).argumentsWith info

def entered (calls : Calls) (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata) : ParserState :=
  let frame := declared calls sources exports info
  {frame with position := calls.helpers.takeToken (textOf sources) frame.position (.word "begin")}

def scanned (calls : Calls) (text : Source) (info : PackageBindings.Metadata) (frame : ParserState) : ApplicationScan :=
  let scan : ScanResult := ⟨frame, frame.assignedInFunctions, false⟩
  calls.applicationTail text (calls.helpers.contextOf scan) (applicationOf (calls.helpers.bodyOf scan))
    .endOnly true (mainCatalog frame info) frame.procedures

def ending (calls : Calls) (text : Source) (result : ApplicationScan) : Nat :=
  calls.helpers.takeToken text (calls.helpers.takeToken text (calls.helpers.takeToken text result.scan.position (.word "end")) (.word "main")) (.symbol ";")

def finish (calls : Calls) (text : Source) (info : PackageBindings.Metadata) (frame : ParserState) (arguments : Bool)
    (result : ApplicationScan) : AnalysisResult :=
  let after := ending calls text result
  if (decide (after = 0) || decide (calls.helpers.skipAt text after ≠ text.length + 1)) || !calls.helpers.completed result.scan.facts.path then invalidAnalysis
  else ⟨true, info, frame.functions, frame.procedures, arguments, result.scan.assigned, result.scan.output⟩

def result (calls : Calls) (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata) : AnalysisResult :=
  let text := textOf sources
  let ctx := contextClauses calls.helpers sources info
  if !calls.helpers.samePackageSpelling text info (calls.helpers.importedPackage (sources.unitSource .mainBody)) || decide (ctx.after = 0) then invalidAnalysis
  else if decide (mainStart calls.helpers sources info = 0) then invalidAnalysis
  else if decide ((argumentFrame calls.helpers sources exports info).position = 0) then invalidAnalysis
  else if decide ((entered calls sources exports info).position = 0) then invalidAnalysis
  else finish calls text info (entered calls sources exports info) ctx.argumentsWith (scanned calls text info (entered calls sources exports info))

private theorem body_eval (calls : Calls) (locals : Locals) :
    runBody calls locals =
      finish calls (locals .source "text") (locals .metadata "info") (locals .state "frame") (locals .contextClauses "context_clauses").argumentsWith
        (scanned calls (locals .source "text") (locals .metadata "info") (locals .state "frame")) := by rfl

def afterRead (calls : Calls) (text : Source) (info : PackageBindings.Metadata) (before : ParserState) (arguments : Bool) : AnalysisResult :=
  let parsed := calls.readDeclarations text before arguments info
  let frame := {parsed with position := calls.helpers.takeToken text parsed.position (.word "begin")}
  if decide (frame.position = 0) then invalidAnalysis else finish calls text info frame arguments (scanned calls text info frame)

attribute [local irreducible] footer bodyInputs finish scanned

private theorem begin_eval (calls : Calls) (locals : Locals) :
    runRead calls locals =
      afterRead calls (locals .source "text") (locals .metadata "info") (locals .state "frame") (locals .contextClauses "context_clauses").argumentsWith := by
  simp only [runRead, beginToken, Native.Command.list, List.foldr, Native.Command.eval, body_eval]
  rfl

private def afterArgument (calls : Calls) (text : Source) (info : PackageBindings.Metadata) (before : ParserState) (arguments : Bool) : AnalysisResult :=
  let arg := if arguments then calls.helpers.argumentAt text before else before
  if decide (arg.position = 0) then invalidAnalysis else afterRead calls text info arg arguments

private theorem argument_eval (calls : Calls) (locals : Locals) :
    optionalArgument.eval (modelFunctions calls.helpers) locals (runRead calls) =
      afterArgument calls (locals .source "text") (locals .metadata "info") (locals .state "frame")
        (locals .contextClauses "context_clauses").argumentsWith := by
  simp only [optionalArgument, Native.Command.list, List.foldr, Native.Command.eval, begin_eval]
  dsimp only [Native.Location.set, Native.Location.expression, Expr.eval, modelFunctions, Field.get,
    Locals.set, sourceText, frame, contextClausesValue, argumentsWith, afterArgument]
  cases flag : (locals .contextClauses "context_clauses").argumentsWith <;>
    simp_all only [Bool.false_eq_true, reduceCtorEq, ↓reduceIte, ↓reduceDIte]

/-- Evaluation quantifies over the original uninitialized locals. Both calls
read their arguments from the live frame at their own source location. -/
theorem eval_result (calls : Calls) (locals : Locals) : eval calls locals =
    result calls (locals .bundle "sources") (locals .state "exports") (locals .metadata "info") := by
  simp only [eval, mainDeclarations_eval, header, startHeader, Native.Command.list, List.foldr, Native.Command.eval, argument_eval]
  rfl

theorem entry_of_acceptance {calls sources exports info} (accepted : (result calls sources exports info).accepted = true) :
    (argumentFrame calls.helpers sources exports info).position ≠ 0 ∧ (entered calls sources exports info).position ≠ 0 := by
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
