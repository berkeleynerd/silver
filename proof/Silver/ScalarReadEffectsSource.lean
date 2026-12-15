module

public import Silver.ScalarReadEffectsNative
public import Silver.SourceDeclarations
public import Silver.ScalarExpressionSpecCertificate
public import Silver.ScalarExpressionBodyCertificate

@[expose] public section

namespace Silver.ScalarReadEffects.SourceBridge
open Silver.SourceBridge Silver.Lexical.SourceBridge PackageBindings

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def matchesHeader := expectedTokens
  "(Item : Packages.State_Declaration; Object : Watched_Object) return Boolean"
def unionHeader := expectedTokens "(Left, Right : Read_Effect) return Read_Effect"
def calleeHeader := expectedTokens
  "(Info : Packages.Metadata; Watch : Watched_Object; Callee : Packages.Routine_Index) return Read_Effect"
def privateHeader := expectedTokens
  "(Info : Packages.Metadata; Object : Watched_Object) return Packages.State_Id"
def objectHeader := expectedTokens
  "(Info : Packages.Metadata; Watch : Watched_Object; Definition : Packages.Name_Span; Kind : Functions.Scalar_Kind; Qualified : Boolean) return Read_Effect"

def privateContract := expectedTokens
  "with Global => null, Post => (Runtime => Private_State_Of'Result <= Info.State_Count, Static => (if Private_State_Of'Result = 0 then (for all State in 1 .. Info.State_Count => not State_Matches (Info.States (State), Object)) else State_Matches (Info.States (Private_State_Of'Result), Object) and then (for all Earlier in 1 .. Private_State_Of'Result - 1 => not State_Matches (Info.States (Earlier), Object))))"
def objectContract := expectedTokens
  "with Global => null, Post => (Static => not Object_Read'Result.Queries_Validity and then (for all I in Packages.Routine_Index => not Object_Read'Result.Direct_Callees (I)) and then Packages.Within (Object_Read'Result.State_Reads, Info.State_Count) and then (for all State in Packages.State_Index => Object_Read'Result.State_Reads (State) = (not Qualified and then State = Private_State_Of (Info, (True, Definition, Kind)))) and then Object_Read'Result.Watched_Object = (not Qualified and then Watch = (True, Definition, Kind)) and then (declare State : constant Packages.State_Id := Private_State_Of (Info, Watch); begin (if State /= 0 then Object_Read'Result.Watched_Object = Object_Read'Result.State_Reads (State))))"
def unionContract := expectedTokens
  "with Global => null, Post => (Static => Union_Reads'Result.Watched_Object = (Left.Watched_Object or Right.Watched_Object) and then Union_Reads'Result.Queries_Validity = (Left.Queries_Validity or Right.Queries_Validity) and then (for all I in Packages.Routine_Index => Union_Reads'Result.Direct_Callees (I) = (Left.Direct_Callees (I) or Right.Direct_Callees (I))) and then (for all State in Packages.State_Index => Union_Reads'Result.State_Reads (State) = (Left.State_Reads (State) or Right.State_Reads (State))))"
def calleeContract := expectedTokens
  "with Global => null, Post => (Static => not Callee_Reads'Result.Queries_Validity and then (for all I in Packages.Routine_Index => Callee_Reads'Result.Direct_Callees (I) = (I = Callee)) and then Callee_Reads'Result.State_Reads = Info.Routines (Callee).May_Read and then Callee_Reads'Result.Watched_Object = (declare State : constant Packages.State_Id := Private_State_Of (Info, Watch); begin State /= 0 and then Info.Routines (Callee).May_Read (State)))"

/-- The discriminant, complete state masks, typed expression bodies and exact
native contracts are selected from authoritative source tokens. No Valid_Metadata
precondition, distinct-name hypothesis or positive-span restriction is added. -/
structure Checked (spec body : List String) : Prop where
  watchShape : discriminatedRecordDeclaration "watched_object" spec = some (expectedTokens
    "(Present : Boolean := False) is record case Present is when True => Definition : Packages.Name_Span; Kind : Functions.Scalar_Kind; when False => null; end case; end record")
  noWatch : Source.declaration "no_watched_object" spec = some (expectedTokens
    "constant Watched_Object := (Present => False)")
  effectShape : recordDeclaration "read_effect" spec = some (expectedTokens
    "record State_Reads : Packages.State_Set; Watched_Object, Queries_Validity : Boolean; Direct_Callees : Packages.Routine_Set; end record")
  empty : Source.declaration "no_reads" spec = some (expectedTokens
    "constant Read_Effect := (Packages.Empty_State_Set, False, False, Packages.Empty_Routine_Set)")
  validity : Source.declaration "validity_read" spec = some (expectedTokens
    "constant Read_Effect := (No_Reads with delta Queries_Validity => True)")
  matchesSignature : functionHeader "state_matches" "is" spec = some matchesHeader
  matchBody : expressionDeclaration "state_matches" spec =
    some (Native.matchesBody.render, expectedTokens "with Global => null")
  unionSignature : functionHeader "union_reads" "is" spec = some unionHeader
  unionBody : expressionDeclaration "union_reads" spec = some (Native.unionBody.render, unionContract)
  calleeSignature : functionHeader "callee_reads" "is" spec = some calleeHeader
  calleeBody : expressionDeclaration "callee_reads" spec = some (Native.calleeBody.render, calleeContract)
  privateSignature : functionHeader "private_state_of" ";" spec = some (privateHeader ++ privateContract)
  privateImplementation : functionHeader "private_state_of" "is" body = some privateHeader
  objectSignature : functionHeader "object_read" ";" spec = some (objectHeader ++ objectContract)
  objectImplementation : functionHeader "object_read" "is" body = some objectHeader
  precedence : Native.matchesBody.wellFormed = true ∧ Native.unionBody.wellFormed = true ∧ Native.calleeBody.wellFormed = true

theorem actual_checked : Checked Source.scalarExpressionSpecTokens Source.scalarExpressionBodyTokens := by
  constructor <;> decide +kernel

abbrev PrivatePost (info : Metadata) (watch : WatchedObject) (result : Nat) : Prop :=
  result ≤ info.states.length ∧
    (if result = 0 then ∀ slot, 0 < slot → slot ≤ info.states.length →
      stateMatches (info.stateAt slot) watch = false
    else stateMatches (info.stateAt result) watch = true ∧
      ∀ slot, 0 < slot → slot < result → stateMatches (info.stateAt slot) watch = false)

theorem private_contract_meaning {info : Metadata} {watch : WatchedObject} {result : Nat}
    (native : PrivatePost info watch result) : result = privateStateOf info watch :=
  privateStateOf_unique info watch result native.1 native.2

/-- The fixed mask representation and Object_Read's proved pointwise contract
determine its entire result. Inactive allocated cells are included. -/
theorem object_contract_meaning {info : Metadata} (capacity : info.states.length ≤ maxStates)
    (watch : WatchedObject) (definition : NameSpan) (kind : ScalarKind) (qualified : Bool)
    (result : ReadEffect) (noQuery : result.queriesValidity = false) (size : result.stateReads.length = maxStates)
    (bits : ∀ slot, 0 < slot → slot ≤ maxStates → result.stateReads.get slot =
      (!qualified && decide (slot = privateStateOf info (some (definition, kind)))) )
    (calleeSize : result.directCallees.length = maxRoutines)
    (noCallees : ∀ slot, 0 < slot → slot ≤ maxRoutines → RoutineSet.get result.directCallees slot = false)
    (watched : result.watchedObject = (!qualified && decide (watch = some (definition, kind)))) :
    result = objectRead info watch definition kind qualified := by
  have targetSize : (objectRead info watch definition kind qualified).stateReads.length = maxStates := by
    cases qualified with
    | true => simp [objectRead, noReads, emptyStateSet]
    | false =>
      change (if privateStateOf info (some (definition, kind)) = 0 then emptyStateSet
        else emptyStateSet.set (privateStateOf info (some (definition, kind)) - 1) true).length = maxStates
      split <;> simp [emptyStateSet]
  have equalMask : result.stateReads = (objectRead info watch definition kind qualified).stateReads := by
    apply List.ext_getElem
    · exact size.trans targetSize.symm
    · intro index leftBound rightBound
      have bounded : index + 1 ≤ maxStates := by omega
      have same := (bits (index + 1) (by omega) bounded).trans
        (objectRead_bit capacity watch definition kind qualified (index + 1) (by omega) bounded).symm
      simpa only [StateSet.get, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem leftBound, List.getElem?_eq_getElem rightBound, Option.getD_some] using same
  have equalWatch := watched.trans (objectRead_spec capacity watch definition kind qualified).2.2.1.symm
  have emptyCallees : result.directCallees = emptyRoutineSet := by
    apply List.ext_getElem
    · exact calleeSize.trans emptyRoutineSet_length.symm
    · intro index leftBound rightBound
      have within : index + 1 ≤ maxRoutines := by omega
      have bit := (noCallees (index + 1) (by omega) within).trans
        (emptyRoutineSet_bit (index + 1) (by omega) within).symm
      simpa only [RoutineSet.get, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem leftBound, List.getElem?_eq_getElem rightBound, Option.getD_some] using bit
  have sameCallees := emptyCallees.trans (objectRead_directCallees info watch definition kind qualified).symm
  calc
    result = ⟨result.stateReads, result.watchedObject, result.queriesValidity, result.directCallees⟩ := rfl
    _ = ⟨(objectRead info watch definition kind qualified).stateReads,
      (objectRead info watch definition kind qualified).watchedObject,
      (objectRead info watch definition kind qualified).queriesValidity,
      (objectRead info watch definition kind qualified).directCallees⟩ := by
        rw [equalMask, equalWatch, noQuery, objectRead_queriesValidity, sameCallees]
    _ = objectRead info watch definition kind qualified := rfl

end Silver.ScalarReadEffects.SourceBridge
