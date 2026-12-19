module

public import Silver.ScalarWorkerAdmission

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.InspectNative
open Compose PackageBindings ApplicationPackageNames
open Silver.SourceBridge (expectedTokens)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The quantified part visits both sides of a routine boundary. Row I
is a protected operation. Its successor owns parameter I, including
the ordinary function in the last iteration. -/
inductive SlotTest
  | procedure | entry | first | count | mode | kind | identity | full

def SlotTest.eval (text : Source) (info : Metadata) (i : Nat) : SlotTest → Bool
  | .procedure => decide ((info.routineAt i).kind = .procedure)
  | .entry => entryAt text (info.routineAt i).specFirst == decide (i = 2)
  | .first => decide ((info.routineAt (i + 1)).formalFirst = i)
  | .count => decide ((info.routineAt (i + 1)).count = 1)
  | .mode => decide ((info.parameterAt i).mode = if i = 1 then .output else .input)
  | .kind => decide ((info.parameterAt i).kind = .integer)
  | .identity => decide ((info.parameterAt i).typeIdentity = 1)
  | .full => decide ((info.parameterAt i).bounds = .full)

def SlotTest.render : SlotTest → List String
  | .procedure => expectedTokens "Info.Routines (I).Kind = Packages.Procedure_Routine"
  | .entry => expectedTokens "Entry_At (Text, Info.Routines (I).Spec_First) = (I = 2)"
  | .first => expectedTokens "Info.Routines (I + 1).Formal_First = I"
  | .count => expectedTokens "Info.Routines (I + 1).Count = 1"
  | .mode => expectedTokens "Info.Parameters (I).Mode = (if I = 1 then Procedures.Output else Procedures.Input)"
  | .kind => expectedTokens "Info.Parameters (I).Kind = Functions.Integer_Kind"
  | .identity => expectedTokens "Info.Parameters (I).Type_Identity = Packages.Integer_Type"
  | .full => expectedTokens "Info.Parameters (I).Bounds = Scalars.Full"

def slotTests : List SlotTest := [.procedure, .entry, .first, .count, .mode, .kind, .identity, .full]

def conjuncts {α : Type} (tests : List α) (eval : α → Bool) : Bool :=
  tests.foldl (fun result t => result && eval t) true

def andThen {α : Type} (tests : List α) (render : α → List String) : List String :=
  List.intercalate ["and", "then"] (tests.map render)

theorem slot_eq (text : Source) (info : Metadata) (i : Nat) :
    conjuncts slotTests (SlotTest.eval text info i) = Admission.slot text info i := rfl

inductive SignatureTest
  | exports | states | protectedCount | routines | parameters | noArguments
  | each (tests : List SlotTest) | function | resultKind | resultIdentity | resultFull

def SignatureTest.eval (text : Source) (info : Metadata) : SignatureTest → Bool
  | .exports => info.exports.isEmpty
  | .states => decide (info.states.length = info.protectedStateCount)
  | .protectedCount => decide (info.protectedRoutineCount = 3)
  | .routines => decide (info.routines.length = 4)
  | .parameters => decide (info.parameters.length = 3)
  | .noArguments => decide ((info.routineAt 1).count = 0)
  | .each tests => [1, 2, 3].all fun i => conjuncts tests (SlotTest.eval text info i)
  | .function => decide ((info.routineAt 4).kind = .function)
  | .resultKind => decide ((info.routineAt 4).resultKind = .integer)
  | .resultIdentity => decide ((info.routineAt 4).resultTypeIdentity = 1)
  | .resultFull => decide ((info.routineAt 4).resultBounds = .full)

def SignatureTest.render : SignatureTest → List String
  | .exports => expectedTokens "Info.Export_Count = 0"
  | .states => expectedTokens "Info.State_Count = Info.Protected_State_Count"
  | .protectedCount => expectedTokens "Info.Protected_Routine_Count = 3"
  | .routines => expectedTokens "Info.Routine_Count = 4"
  | .parameters => expectedTokens "Info.Parameter_Count = 3"
  | .noArguments => expectedTokens "Info.Routines (1).Count = 0"
  | .each tests => expectedTokens "(for all I in 1 .. 3 =>" ++ andThen tests SlotTest.render ++ [")"]
  | .function => expectedTokens "Info.Routines (4).Kind = Packages.Function_Routine"
  | .resultKind => expectedTokens "Info.Routines (4).Result_Kind = Functions.Integer_Kind"
  | .resultIdentity => expectedTokens "Info.Routines (4).Result_Type_Identity = Packages.Integer_Type"
  | .resultFull => expectedTokens "Info.Routines (4).Result_Bounds = Scalars.Full"

def signatureTests : List SignatureTest :=
  [.exports, .states, .protectedCount, .routines, .parameters, .noArguments, .each slotTests,
   .function, .resultKind, .resultIdentity, .resultFull]

def signatureBody := andThen signatureTests SignatureTest.render

def signatureEval (text : Source) (info : Metadata) :=
  conjuncts signatureTests (SignatureTest.eval text info)

theorem signature_eq (text : Source) (info : Metadata) :
    signatureEval text info = Admission.signatures text info := rfl

/-- Negative tests occur in an or-else guard. The first failure returns
before the name lookup. A non-entry function body must also be ordinary. -/
inductive Failure
  | incomplete | formalRange | functionEntry | resultRange | expression | wrongEntry
  | reads | writes | calls | lock | effects

def Failure.eval (text : Source) (info : Metadata) : Failure → Bool
  | .incomplete => !decide (info.completed = 4)
  | .formalRange => !decide (1 ≤ (info.parameterAt 1).bodyTypeName.after ∧
      (info.parameterAt 1).bodyTypeName.after ≤ text.length)
  | .functionEntry => entryAt text (info.routineAt 4).bodyFirst
  | .resultRange => !decide (1 ≤ (info.routineAt 4).bodyResultName.after ∧
      (info.routineAt 4).bodyResultName.after ≤ text.length)
  | .expression => !decide (tokenAfter text
      (tokenAfter text (info.routineAt 4).bodyResultName.after (.word "is")) (.symbol "(") = 0)
  | .wrongEntry => [1, 2, 3].any fun i => entryAt text (info.routineAt i).bodyFirst != decide (i = 2)
  | .reads => !decide ((info.routineAt 4).mayRead = emptyStateSet)
  | .writes => !decide ((info.routineAt 4).mayWrite = emptyStateSet)
  | .calls => !decide ((info.routineAt 4).directCallees = emptyRoutineSet)
  | .lock => (info.routineAt 4).acquiresProtected
  | .effects => !decide ((info.routineAt 4).effectSummary = {})

def Failure.render : Failure → List String
  | .incomplete => expectedTokens "Info.Completed /= 4"
  | .formalRange => expectedTokens "Formal.Body_Type_Name.After not in Text'Range"
  | .functionEntry => expectedTokens "Entry_At (Text, Compute.Body_First)"
  | .resultRange => expectedTokens "Compute.Body_Result_Name.After not in Text'Range"
  | .expression => expectedTokens "Take_Token (Text, Take_Token (Text, Compute.Body_Result_Name.After," ++
      expectedTokens "Is_Keyword), Left_Parenthesis) /= 0"
  | .wrongEntry => expectedTokens "(for some I in 1 .. 3 => Entry_At (Text, Info.Routines (I).Body_First) /= (I = 2))"
  | .reads => expectedTokens "Compute.May_Read /= Packages.Empty_State_Set"
  | .writes => expectedTokens "Compute.May_Write /= Packages.Empty_State_Set"
  | .calls => expectedTokens "Compute.Direct_Callees /= Packages.Empty_Routine_Set"
  | .lock => expectedTokens "Compute.Acquires_Protected"
  | .effects => expectedTokens "Compute.Effects /= Procedures.No_Effects"

def failures : List Failure := [.incomplete, .formalRange, .functionEntry, .resultRange, .expression,
  .wrongEntry, .reads, .writes, .calls, .lock, .effects]

inductive BarrierTest | member | boolean | visible

def BarrierTest.eval (text : Source) (info : Metadata) (name : NameSpan) (index : Nat) : BarrierTest → Bool
  | .member => decide (1 ≤ index ∧ index ≤ info.protectedStateCount)
  | .boolean => decide ((info.stateAt index).kind = .boolean)
  | .visible => !sameName (metadataText text) name (info.parameterAt 1).bodyName

def BarrierTest.render : BarrierTest → List String
  | .member => expectedTokens "Cell in 1 .. Info.Protected_State_Count"
  | .boolean => expectedTokens "Info.States (Cell).Kind = Functions.Boolean_Kind"
  | .visible => expectedTokens "not Packages.Same_Name (Text, Barrier, Formal.Body_Name)"

def barrierTests : List BarrierTest := [.member, .boolean, .visible]

def actionBody : List String :=
  expectedTokens "use type Packages.Routine_Set; use type Procedures.Effect_Summary;" ++
  expectedTokens "Formal : constant Packages.Formal := Info.Parameters (1);" ++
  expectedTokens "Compute : constant Packages.Routine := Info.Routines (4);" ++
  expectedTokens "Barrier : Packages.Name_Span; Cell : Packages.State_Id; begin if" ++
  List.intercalate ["or", "else"] (failures.map Failure.render) ++
  expectedTokens "then return False; end if;" ++
  expectedTokens "Barrier := Barrier_Name (Text, Take_Token (Text, Formal.Body_Type_Name.After, Right_Parenthesis));" ++
  expectedTokens "Cell := Packages.Lookup_State (Text, Info, Barrier); return" ++
  andThen barrierTests BarrierTest.render ++ [";", "end", "scalar_actions", ";"]

def actionEval (text : Source) (info : Metadata) : Bool :=
  if failures.foldl (fun bad t => bad || t.eval text info) false then false else
  let name := barrierName text (tokenAfter text (info.parameterAt 1).bodyTypeName.after (.symbol ")"))
  let index := lookupState (metadataText text) info name
  conjuncts barrierTests (BarrierTest.eval text info name index)

private theorem failed (guard result : Bool) :
    (if guard then false else result) = (!guard && result) := by cases guard <;> rfl

private theorem entry_kinds (text : Source) (info : Metadata) :
    (!Failure.eval text info .wrongEntry) =
      [1,2,3].all (fun i => entryAt text (info.routineAt i).bodyFirst == decide (i = 2)) := by
  simp only [Failure.eval, List.any_cons, List.any_nil, List.all_cons, List.all_nil, bne,
    Bool.not_or, Bool.not_not, Bool.not_false]

theorem action_eq (text : Source) (info : Metadata) :
    actionEval text info = Admission.actions text info := by
  unfold actionEval
  rw [failed]
  simp only [failures, List.foldl_cons, List.foldl_nil, Bool.not_or, entry_kinds]
  simp only [Admission.actions, Admission.cell, Admission.barrier, Failure.eval, barrierTests, conjuncts,
    List.foldl_cons, List.foldl_nil, BarrierTest.eval, Bool.not_not, Bool.not_false, Bool.true_and,
    Bool.and_assoc] <;> rfl

end Silver.Packages.ProtectedObjects.ScalarWorkers.InspectNative
