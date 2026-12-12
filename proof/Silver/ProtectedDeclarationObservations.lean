module

public import Silver.ProtectedDeclarationNative
public import Silver.ApplicationPackageDeclarationsLoopSimulation

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.DeclarationNative
open Compose PackageBindings ApplicationNative ApplicationPackageDeclarations Control
open ApplicationPackageProcedure (ProcedureCalls)
open ApplicationPackageNames

set_option backward.dsimp.instances true
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def procedures (other : ProcedureCalls) : ProcedureCalls :=
  {other with memberSignature := readMemberSignature}

def arguments (prior : Locals) (source : Source) (frame : ParserState) (metadata : Metadata) : Locals :=
  ((prior.set .source "text" source).set .state "outer" frame).set .metadata "info" metadata

def project (locals : Locals) : State :=
  ⟨locals .metadata "info", locals .state "outer", locals .state "inner", locals .nameSpan "name"⟩

def context (locals : Locals) : Source × State := (locals .source "text", project locals)

def result (locals : Locals) : SpecificationResult := ⟨locals .metadata "info", locals .state "outer"⟩

def entering (source : Source) : Step State State → Observation (Source × State) SpecificationResult
  | .rejected info => .returned (rejectedSpecification info)
  | .next state | .finished state => .next (source, state)

macro "decl_values" : tactic => `(tactic|
  dsimp +instances only [Statement.eval, Statement.list, TableKind.resize, Place.expression, Place.set,
    ApplicationPackageProcedure.Primitive.eval, Expr.eval, Updates.eval, Field.get, Field.set, Index.get, Index.set,
    Function.comp_apply, Declaration.eval, Declaration.names, Initialization.value, Declarations.restore, List.foldr, List.foldl,
    Control.constant, Control.localDeclaration, functions, procedures, call2, call3, call4, take, word,
    text, outer, inner, nextFrame, info, object, before, endFirst, endAfter, first, last, name, item, pos,
    count, routineCount, protectedName, closingName, rejectIf, rejected, annotations, context, project, result])

macro "decl_lookups" : tactic => `(tactic|
  simp only [Declaration.names, List.append_nil, Locals.set, reduceCtorEq, String.reduceEq, ↓reduceIte, ↓reduceDIte, List.flatMap_cons,
    List.flatMap_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false])

theorem enter_observation (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Backing) (prior : Locals) (source : Source) (frame : ParserState) (metadata : Metadata) :
    enter.eval (functions reader) (procedures other) backing
      (declarations.foldl (Declaration.eval (functions reader)) (arguments prior source frame metadata))
      (fun store => Observation.next (context store)) (fun store => .returned (result store))
      (fun store => .exited (context store)) = entering source (start source frame metadata) := by
  unfold enter declarations arguments start
  decl_values
  decl_lookups
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', or_assoc]
  split <;> rfl

theorem member_guard (reader : BooleanElaboration.Native.Reader) (locals : Locals) :
    membersGuard.eval (functions reader) locals = true ↔
      (locals .state "inner").position ≠ 0 ∧
      packageWord (locals .source "text") (locals .state "inner").position "private" = 0 := by
  unfold membersGuard
  decl_values
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem component_guard (reader : BooleanElaboration.Native.Reader) (locals : Locals) :
    componentsGuard.eval (functions reader) locals = true ↔
      tokenAfter (locals .source "text") (locals .state "inner").position (.word "end") = 0 := by
  unfold componentsGuard
  decl_values
  simp only [decide_eq_true_eq]

theorem finish_observation (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Backing) (store : Locals) :
    finish.eval (functions reader) (procedures other) backing store result result result =
      Specification.finish (store .source "text") (project store) := by
  unfold finish Specification.finish finishWith
  decl_values
  decl_lookups
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', or_assoc]

theorem member_observation (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Backing) (store : Locals) (inside : membersGuard.eval (functions reader) store = true) :
    member.eval (functions reader) (procedures other) backing store
      (fun s => Observation.next (context s)) (fun s => .returned (result s)) (fun s => .exited (context s)) =
      entering (store .source "text") (signatureStep (modelReaders reader) (store .source "text") (project store)) := by
  obtain ⟨nonzero, privateWord⟩ := (member_guard ..).mp inside
  unfold member signatureStep
  decl_values
  decl_lookups
  simp only [modelReaders, nonzero, privateWord, ne_eq, not_true_eq_false, or_self, ↓reduceIte,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  let parsed := readMemberSignature (store .source "text") (store .state "inner")
    (store .metadata "info")
  let registered : Metadata := {parsed.info with protectedRoutineCount := parsed.info.routines.length}
  let memberName := (registered.routineAt parsed.info.routines.length).specName
  let hidden := ApplicationPackageFrames.hideOuter (store .source "text") (store .state "inner")
    registered memberName
  by_cases bad : parsed.header.position ≤ (store .state "inner").position ∨ parsed.info.routines.length = 0 <;>
    by_cases invalid : validName (metadataText (store .source "text")) memberName = false <;>
      by_cases invisible : hidden.position = 0
  all_goals dsimp only [parsed, registered, memberName, hidden] at bad invalid invisible
  all_goals simp only [bad, invalid, invisible, ↓reduceIte, entering]
  all_goals first | rfl | (decl_values; decl_lookups)

def fieldObservation (source : Source) : Step State SpecificationResult → Observation (Source × State) SpecificationResult
  | .rejected info => .returned (rejectedSpecification info)
  | .next state => .next (source, state)
  | .finished result => .returned result

theorem component_observation (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Backing) (store : Locals) (inside : componentsGuard.eval (functions reader) store = true) :
    component.eval (functions reader) (procedures other) backing store
      (fun s => Observation.next (context s)) (fun s => .returned (result s)) (fun s => .exited (context s)) =
      fieldObservation (store .source "text") (componentStep (modelReaders reader) (store .source "text") (project store)) := by
  have unfinished := (component_guard ..).mp inside
  unfold component componentStep
  decl_values
  decl_lookups
  simp only [modelReaders, unfinished, ne_eq, not_true_eq_false, ↓reduceIte,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', fieldObservation, or_assoc,
    Storage.resize_length, Nat.add_sub_cancel, Storage.write_after_resize, List.length_append, List.length_singleton]
  repeat' first | rfl | split

end Silver.Packages.ProtectedObjects.Specification.DeclarationNative
