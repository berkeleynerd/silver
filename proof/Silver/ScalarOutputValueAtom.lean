module

public import Silver.ScalarOutputIndexedAtom

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText.ValueAtom
open Compose Initializers Predicate PackageBindings ScalarReadEffects ScalarExpression.Native SourceBridge

inductive Choice | quoted | slice | reference | image

inductive Guard | quoted | slice | reference

def Guard.test (text : Source) (ctx : ParseContext) (quoted : ValueResult) (h : IndexedAtom.Head) : Guard → Bool
  | .quoted => decide (quoted.after ≠ 0)
  | .slice => decide (h.target ≠ 0 ∧ h.info.isCharacter = false ∧ h.start ≠ 0)
  | .reference => decide (h.target ≠ 0 ∧ h.info.isCharacter = false ∧ ScalarExpression.lookup text ctx.scalarNames h.first h.after = 0)

def Guard.render : Guard → List String
  | .quoted => expectedTokens "Quoted.After /= 0"
  | .slice => expectedTokens "Index /= 0 and then not Names.Items (Index).Is_Character and then Take_Token (Text, After, Left_Parenthesis) /= 0"
  | .reference => expectedTokens "Index /= 0 and then not Names.Items (Index).Is_Character and then Scalar_Expressions.Lookup (Text, Scalar_Names, First, After) = 0"

inductive Branches | finish (kind : Choice) | test (guard : Guard) (kind : Choice) (rest : Branches)

def branches : Branches := .test .quoted .quoted (.test .slice .slice (.test .reference .reference (.finish .image)))

def Branches.select (guards : Guard → Bool) : Branches → Choice
  | .finish kind => kind
  | .test criterion kind rest => if guards criterion then kind else rest.select guards

def choose (text : Source) (ctx : ParseContext) (quoted : ValueResult) (h : IndexedAtom.Head) : Choice :=
  branches.select (Guard.test text ctx quoted h)

def reference (h : IndexedAtom.Head) : Atom :=
  ⟨⟨h.after, h.info.valueFirst, h.info.staticLength, h.info.staticLength, h.info.dynamic, true, false, h.target,
    1, .singleton h.info.firstIndex, if h.info.dynamic then ⟨0, maxSourceLength⟩ else .singleton h.info.lastIndex⟩, noReads⟩

def read (text : Source) (ctx : ParseContext) (p : Nat) (integer : Nat → FullResult) : Atom :=
  let h := IndexedAtom.headAt text ctx p
  let quoted := literalAt text h.first
  match choose text ctx quoted h with
  | .quoted => ⟨quoted, noReads⟩
  | .slice => IndexedAtom.read text ctx p false integer
  | .reference => reference h
  | .image => ImageAtom.read text ctx p integer

/-- Retain every value/admission field and the full caller-state mask while
comparing queries for different watched declarations. -/
def unwatchedInteger (v : FullResult) : FullResult := ⟨v.toResult, ⟨v.reads.stateReads, false⟩⟩

def unwatchedAtom (v : Atom) : Atom := ⟨v.toValueResult, ⟨v.reads.stateReads, false⟩⟩

private theorem erase_if (test : Prop) [Decidable test] (yes no : Atom) :
    unwatchedAtom (if test then yes else no) = if test then unwatchedAtom yes else unwatchedAtom no := by
  split <;> rfl

theorem erase_image (text : Source) (ctx : ParseContext) (p : Nat) (integer : Nat → FullResult) :
    unwatchedAtom (ImageAtom.read text ctx p integer) = ImageAtom.read text ctx p (unwatchedInteger ∘ integer) := by
  simp only [ImageAtom.read, Function.comp_apply, unwatchedInteger, erase_if]
  rfl

set_option maxRecDepth 4096 in
theorem erase_indexed (text : Source) (ctx : ParseContext) (p : Nat) (element : Bool) (integer : Nat → FullResult) :
    unwatchedAtom (IndexedAtom.read text ctx p element integer) =
      IndexedAtom.read text ctx p element (unwatchedInteger ∘ integer) := by
  let h := IndexedAtom.headAt text ctx p
  let lo := integer h.start
  let mark := fixedAfter text lo.after ".." false
  let hi := integer mark
  have sameAfter (v : FullResult) : (unwatchedInteger v).after = v.after := rfl
  have sameBounds (v : FullResult) : (unwatchedInteger v).bounds = v.bounds := rfl
  have elementGuard (following : Nat) : IndexedAtom.rejectsElement p following h.info (unwatchedInteger lo) =
      IndexedAtom.rejectsElement p following h.info lo := rfl
  have sliceGuard (following : Nat) :
      IndexedAtom.rejectsSlice text ctx p following h.info (unwatchedInteger lo) (unwatchedInteger hi) =
      IndexedAtom.rejectsSlice text ctx p following h.info lo hi := rfl
  by_cases bad : IndexedAtom.tests.any (IndexedAtom.Test.eval text ctx p h element) = true
  · simp only [IndexedAtom.read, ← show h = IndexedAtom.headAt text ctx p from rfl, bad, ↓reduceIte]
    rfl
  by_cases empty : lo.after = 0 ∨ lo.bounds.isEmpty = true
  · simp only [IndexedAtom.read, ← show h = IndexedAtom.headAt text ctx p from rfl, bad, ↓reduceIte,
      Function.comp_apply, ← show lo = integer h.start from rfl, unwatchedInteger, empty]
    rfl
  cases element with
  | true =>
    by_cases denied : IndexedAtom.rejectsElement p (fixedAfter text lo.after ")" false) h.info lo = true
    all_goals
      simp [IndexedAtom.read, ← show h = IndexedAtom.headAt text ctx p from rfl, bad,
        ← show lo = integer h.start from rfl, Function.comp_apply, sameAfter, sameBounds, empty, elementGuard, denied]
      rfl
  | false =>
    by_cases missing : mark = 0
    · simp [IndexedAtom.read, ← show h = IndexedAtom.headAt text ctx p from rfl, bad,
        ← show lo = integer h.start from rfl, Function.comp_apply, empty, unwatchedInteger, ← show mark = fixedAfter text lo.after ".." false from rfl, missing]
      rfl
    by_cases denied : IndexedAtom.rejectsSlice text ctx p (fixedAfter text hi.after ")" false) h.info lo hi = true
    all_goals by_cases large : StringIndexing.sliceMaximum lo.bounds hi.bounds > maxSourceLength
    all_goals
      simp [IndexedAtom.read, ← show h = IndexedAtom.headAt text ctx p from rfl, bad,
        ← show lo = integer h.start from rfl, Function.comp_apply, sameAfter, sameBounds, empty,
        ← show mark = fixedAfter text lo.after ".." false from rfl, missing, ← show hi = integer mark from rfl,
        sliceGuard, denied, large]
      rfl

theorem erase_value (text : Source) (ctx : ParseContext) (p : Nat) (integer : Nat → FullResult) :
    unwatchedAtom (read text ctx p integer) = read text ctx p (unwatchedInteger ∘ integer) := by
  dsimp only [read]
  split
  · rfl
  · apply erase_indexed
  · rfl
  · apply erase_image

theorem erase_integer_watch (ctx : ReadEffects.Context) (watch : WatchedObject) (bodies flow parsed) :
    unwatchedInteger (integerResult {ctx with watch} bodies flow parsed) = unwatchedInteger (integerResult ctx bodies flow parsed) := by
  cases parsed with
  | none => rfl
  | some v =>
    simp only [integerResult]
    split
    · rfl
    · cases found : v.value.term.infer (checkAt (expressionActualOps (callerAt ctx.names)) v.value.entries bodies) flow with
      | none => rfl
      | some bounds =>
        exact congrArg (fun mask => (⟨⟨v.after, bounds, v.value.term.readCount, v.value.term.sourceStatic ctx.names.scalarNames⟩,
          ⟨mask, false⟩⟩ : FullResult)) (ReadEffects.complete_watch ctx watch (.integer v.value.term) v.value.entries)

noncomputable def reached (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (policy : NativeInput.Policy) (facts : ActiveFlow) (model : ActiveFlow → Flow) (bodies : Bodies)
    (lengths : ConditionGrammar file.prefixBytes) (p : Nat) : Atom :=
  read file.prefixBytes ctx p (NativeInput.callsAt file ctx catalog policy facts model bodies lengths).integer

attribute [local irreducible] reachedSource integerResult

theorem reached_watch (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (policy : NativeInput.Policy) (watch : WatchedObject) (facts : ActiveFlow) (model : ActiveFlow → Flow) (bodies : Bodies)
    (lengths : ConditionGrammar file.prefixBytes) (p : Nat) :
    unwatchedAtom (reached file ctx catalog {policy with watch} facts model bodies lengths p) =
      unwatchedAtom (reached file ctx catalog policy facts model bodies lengths p) := by
  unfold reached
  rw [erase_value, erase_value]
  apply congrArg (read file.prefixBytes ctx p)
  funext cursor
  dsimp only [Function.comp_apply, NativeInput.callsAt, NativeInput.concrete]
  exact erase_integer_watch ⟨ctx, catalog, policy.watch⟩ watch bodies (model facts) _

/-- This is the shared Read_String_In_Flow path for output, declarations and
comparisons. The original physical flow, mask, catalogue and typed array mode
are inherited by every reached nested Image or fixed String endpoint. -/
noncomputable def readInFlow (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (policy : NativeInput.Policy) (facts : ActiveFlow) (model : ActiveFlow → Flow) (bodies : Bodies)
    (lengths : ConditionGrammar file.prefixBytes) (p : Nat) : Result :=
  expression file.prefixBytes ctx.elaborating (reached file ctx catalog policy facts model bodies lengths) p

theorem readInFlow_watch (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (policy : NativeInput.Policy) (watch : WatchedObject) (facts : ActiveFlow) (model : ActiveFlow → Flow) (bodies : Bodies)
    (lengths : ConditionGrammar file.prefixBytes) (p : Nat) :
    SameResult (readInFlow file ctx catalog {policy with watch} facts model bodies lengths p)
      (readInFlow file ctx catalog policy facts model bodies lengths p) := by
  apply tail_mask _ _ _ _ _ _ ⟨rfl, rfl⟩
  intro cursor
  have eq := reached_watch file ctx catalog policy watch facts model bodies lengths cursor
  have sameValue := congrArg Atom.toValueResult eq
  have sameReads := congrArg (fun v : Atom => v.reads.stateReads) eq
  exact ⟨sameValue, sameReads⟩

def Choice.render : Choice → List String
  | .quoted => ["quoted"]
  | .slice => expectedTokens "Indexed_At (Text, Position, Names, Scalar_Names, Arrays, Initials, Elaborating, False, Context_First, Facts, Declaration_Count, Exec_Context => Exec_Context, Catalog => Catalog, Policy => Policy)"
  | .reference => (expectedTokens "(After => After, Value_First => Names.Items (Index).Value_First, Minimum_Length => Names.Items (Index).Static_Length, Static_Length => Names.Items" ++
    expectedTokens "(Index).Static_Length, Dynamic_Seen => Names.Items (Index).Dynamic, Nonliteral_Seen => True, Empty_Value => False, Reference => Index, Operands => 1, Reads =>" ++
    expectedTokens "Scalar_Expressions.No_Reads, First_Index => Scalars.Singleton (Names.Items (Index).First_Index), Last_Index => (if Names.Items (Index).Dynamic then (0," ++
    expectedTokens "Max_Source_Length) else Scalars.Singleton (Names.Items (Index).Last_Index)))")
  | .image => expectedTokens "Image_At (Text, Position, Names, Scalar_Names, Integer_Hidden, Arrays, Initials, Elaborating, Facts, Declaration_Count, Exec_Context => Exec_Context, Catalog => Catalog, Policy => Policy)"

def Branches.render (first : Bool) : Branches → List String
  | .finish kind => ["else"] ++ kind.render
  | .test criterion kind rest => [if first then "if" else "elsif"] ++ criterion.render ++ ["then"] ++ kind.render ++ rest.render false

def bodyTokens := (expectedTokens "declare First : constant Literal_Position := Skip_At (Text, Position); Quoted : constant Value_Result := Literal_At (Text, First); After : constant Literal_Position" ++
    expectedTokens ":= Name_After (Text, First); Index : constant Binding_Count := Lookup_Name (Text, Names, First, After); begin (") ++ branches.render true ++ [")"]

def header := (expectedTokens "(Text : String; Position : Literal_Position; Names : Binding_Environment; Scalar_Names : Scalar_Expressions.Environment := Scalar_Expressions.Empty_Environment;" ++
    expectedTokens "Integer_Hidden : Boolean := False; Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata; Initials : Array_Bindings.Element_Array :=" ++
    expectedTokens "Array_Bindings.Empty_Values; Elaborating : Boolean := False; Context_First : Cursor := 1; Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count :" ++
    expectedTokens "Scalar_Expressions.Binding_Count := 0; Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions; Policy : Input_Policy :=" ++
    expectedTokens "Ordinary_Input) return Value_Result")

def flowHeader := (expectedTokens "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values;" ++
    expectedTokens "Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) return Expression_Result")

def flowBody := (expectedTokens "begin return Expression_At (Text, Position, Context.Names, Context.Scalar_Names, Integer_Hidden => Context.Integer_Hidden or else Boolean_Hides_Integer (Text," ++
    expectedTokens "Context.Boolean_Names) or else (Context.Mask_First /= 0 and then Name_Is (Text, Context.Mask_First, Context.Mask_After, Integer_Type_Word)), Arrays =>" ++
    expectedTokens "Context.Array_Names, Initials => Initials, Elaborating => Context.Elaborating, Context_First => Context.Context_First, Facts => Facts, Declaration_Count =>" ++
    expectedTokens "Context.Declaration_Count, Exec_Context => Context, Catalog => Catalog, Policy => Policy); end Read_String_In_Flow;")

structure Checked (tokens : List String) : Prop where
  header : functionHeader "value_at" "is" tokens = some ValueAtom.header
  body : Source.expressionBody "value_at" tokens = some bodyTokens
  flowHeader : functionHeader "read_string_in_flow" "is" tokens = some ValueAtom.flowHeader
  flowBody : BooleanDeclarationNative.SourceChecks.ordinaryFunction "read_string_in_flow" tokens = some ValueAtom.flowBody

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText.ValueAtom
