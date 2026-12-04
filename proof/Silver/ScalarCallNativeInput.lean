module

public import Silver.ScalarCallReachedReaders
public import Silver.ScalarCallExpressionObligations
public import Silver.ScalarCallReadEffectWatch
public import Silver.ComposeBooleanDeclarationSource

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeInput
open Predicate PackageBindings ScalarReadEffects ScalarExpression.Native SourceBridge

structure Result where
  after : Nat
  reads : ReadEffect

def invalid : Result := ⟨0, noReads⟩

/-- Native calls retain the incoming policy's mask, array mode and watch.
The concrete readers below close these arguments over the same original flow. -/
structure Calls where
  masked : Nat → Bool
  array : Nat → Nat → Nat
  boolean : Nat → ConditionResult × ReadEffect
  integer : Nat → FullResult

inductive Branch | array | boolean | integer

def Branch.eval (calls : Calls) (formal : FunctionBindings.Formal) (position : Nat) : Branch → Result
  | .array => if calls.masked position then invalid else ⟨calls.array position formal.typeId, noReads⟩
  | .boolean => let value := calls.boolean position
      if value.1.after = 0 then invalid else ⟨value.1.after, value.2⟩
  | .integer => let value := calls.integer position
      if value.after = 0 ∨ value.bounds.isEmpty ∨ !value.bounds.included formal.bounds then invalid
      else ⟨value.after, value.reads⟩

def Branch.render : Branch → List String
  | .array => expectedTokens "declare First : constant Literal_Position := Skip_At (Text, Position); After : constant Literal_Position := Name_After (Text, First); Name : constant Packages.Name_Span := (First, After); begin if Packages.Same_Name (Text, Name, Policy.Mask) or else Packages.Same_Name (Text, Name, (Context.Mask_First, Context.Mask_After)) then return Invalid_Input; end if; return (Array_Actual_After (Text, Context, Position, Parameter.Type_Id), Scalar_Expressions.No_Reads); end;"
  | .boolean => expectedTokens "declare Condition : Condition_Result (Facts.Count); begin Read_Condition_Into (Text, Context, Position, Facts, Condition, Initials, Catalog, Policy); return (if Condition.After = 0 then Invalid_Input else (Condition.After, Condition.Reads)); end;"
  | .integer => expectedTokens "declare Value : constant Scalar_Expressions.Expression_Result := Read_Integer_Expression (Text, Position, Context.Scalar_Names, Policy.Mask.First, Policy.Mask.After, Arrays => Context.Array_Names, Initials => Initials, Elaborating => Context.Elaborating, Array_Reads => Policy.Array_Reads, Facts => Facts, Declaration_Count => Context.Declaration_Count, Exec_Context => Context, Catalog => Catalog, Watch => Policy.Watch); begin return (if Value.After = 0 or else Scalars.Is_Empty (Value.Bounds) or else not Included (Value.Bounds, Parameter.Bounds) then Invalid_Input else (Value.After, Value.Reads)); end;"

structure Body where
  nominal : Branch
  flag : Branch
  scalar : Branch

def implementation : Body := ⟨.array, .boolean, .integer⟩

def Body.eval (body : Body) (calls : Calls) (formal : FunctionBindings.Formal) (position : Nat) : Result :=
  if position = 0 then invalid
  else if formal.typeId ≠ 0 then body.nominal.eval calls formal position
  else if formal.kind = .boolean then body.flag.eval calls formal position
  else body.scalar.eval calls formal position

def Body.render (body : Body) : List String :=
  expectedTokens "begin if Position = 0 then return Invalid_Input; elsif Parameter.Type_Id /= 0 then" ++
    body.nominal.render ++ expectedTokens "elsif Parameter.Kind = Functions.Boolean_Kind then" ++
    body.flag.render ++ expectedTokens "else" ++ body.scalar.render ++ expectedTokens "end if; end Read_Function_Input;"

def header : List String := expectedTokens "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Catalog : Function_Catalog; Parameter : Functions.Formal; Policy : Input_Policy; Initials : Array_Bindings.Element_Array) return Input_Result"

structure Checked (tokens : List String) : Prop where
  signature : functionHeader "read_function_input" "is" tokens = some header
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "read_function_input" tokens = some implementation.render

def parsedResult (effects : ReadEffects.Context) (parsed : ParsedInput ReadExpression) : Result :=
  ⟨parsed.after, ReadEffects.complete effects parsed.value.term parsed.value.nested⟩

def projected (effects : ReadEffects.Context) (value : Option (ParsedInput ReadExpression)) : Result :=
  (value.map (parsedResult effects)).getD invalid

def concrete (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (watch : WatchedObject) (facts : ActiveFlow) (model : ActiveFlow → Flow)
    (bodies : Bodies) (ints : Grammar file.prefixBytes IntegerOperand) (conds : ConditionGrammar file.prefixBytes) : Calls where
  masked := nominalMasked file ctx mask
  array := arrayActualAfter file.prefixBytes ctx
  boolean p := match conds.read facts p with
    | none => (invalidCondition facts, noReads)
    | some r => (r.result, ReadEffects.complete ⟨ctx, catalog, watch⟩ (.boolean r.original.value.term) r.original.value.entries)
  integer p := integerResult ⟨ctx, catalog, watch⟩ bodies (model facts) (ints.read p)

/-- This is equality of the complete cursor/effect record, including rejection.
Array actuals have no scalar reads; masks still reject hidden nominal names.
The count hypothesis is supplied by the counted original Integer grammar. -/
theorem input_projection (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (watch : WatchedObject) (facts : ActiveFlow) (model : ActiveFlow → Flow)
    (bodies : Bodies) (ints : Grammar file.prefixBytes IntegerOperand) (conds : ConditionGrammar file.prefixBytes)
    (formal : FunctionBindings.Formal) (p : Nat) (bounded : p ≤ file.prefixBytes.length + 1)
    (counted : ∀ v, ints.At p v → v.value.term.readCount ≤ ScalarExpression.maxOperands) :
    implementation.eval (concrete file ctx catalog mask watch facts model bodies ints conds) formal p =
      projected ⟨ctx, catalog, watch⟩ (readReachedInput file ctx mask facts model bodies ints conds formal p) := by
  by_cases zero : p = 0
  · simp [Body.eval, readReachedInput, zero, projected]
  by_cases nominal : formal.typeId ≠ 0
  · by_cases masked : nominalMasked file ctx mask p = true
    · simp [Body.eval, implementation, Branch.eval, concrete, readReachedInput, zero, nominal, masked, projected]
    · have visible : nominalMasked file ctx mask p = false := Bool.eq_false_iff.mpr masked
      by_cases absent : arrayActualAfter file.prefixBytes ctx p formal.typeId = 0
      all_goals simp [Body.eval, implementation, Branch.eval, concrete, readReachedInput, zero, nominal,
        visible, absent, projected, parsedResult, arrayInput, ReadExpression.atom,
        ReadEffects.complete, ReadEffects.actual, collectReads, invalid, unionReads_empty_right _ noReads_canonical]
  · have scalar : formal.typeId = 0 := Classical.not_not.mp nominal
    cases kind : formal.kind with
    | boolean =>
      cases read : conds.read facts p with
      | none => simp [Body.eval, implementation, Branch.eval, concrete, readReachedInput, zero, scalar, kind,
          read, projected, invalidCondition]
      | some value =>
        have span := conds.bounds bounded ((conds.recognizes bounded).mp read)
        have positive : value.original.after ≠ 0 := by omega
        simp [Body.eval, implementation, Branch.eval, concrete, readReachedInput, zero, scalar, kind,
          read, ConditionReading.result, positive, projected, parsedResult, Parsed.input]
    | integer =>
      cases read : ints.read p with
      | none => simp [Body.eval, implementation, Branch.eval, concrete, readReachedInput, zero, scalar, kind,
          read, integerResult, fullInvalid, ScalarExpression.invalid, projected]
      | some value =>
        have source := (ints.recognizes bounded).mp read
        have span := ints.bounds bounded source
        have positive : value.after ≠ 0 := by omega
        have count := counted value source
        cases inferred : value.value.term.infer (checkAt (expressionActualOps (callerAt ctx)) value.value.entries bodies) (model facts) with
        | none => simp [Body.eval, implementation, Branch.eval, concrete, readReachedInput, zero, scalar, kind,
            read, integerResult, positive, Nat.not_lt.mpr count, inferred, fullInvalid, ScalarExpression.invalid, projected]
        | some bounds =>
          by_cases empty : bounds.isEmpty = true <;> by_cases fits : bounds.included formal.bounds = true
          all_goals simp [Body.eval, implementation, Branch.eval, concrete, readReachedInput, zero, scalar, kind,
            read, integerResult, positive, Nat.not_lt.mpr count, inferred, empty, fits, projected, parsedResult, Parsed.input]

end Silver.ScalarFunctions.Occurrence.Mixed.NativeInput
