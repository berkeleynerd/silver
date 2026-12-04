module

public import Silver.ScalarOutputTextLoop
public import Silver.ScalarCallNativeInputMeaning
public import Silver.ScalarInitializerTextSource
public import Silver.IntegerImageNative

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText.ImageAtom
open Compose Initializers Predicate PackageBindings ScalarReadEffects ScalarExpression.Native SourceBridge

structure Prefix where
  first : Nat
  typeAfter : Nat
  attributeFirst : Nat
  attributeAfter : Nat
  start : Nat

def readPrefix (text : Source) (p : Nat) : Prefix :=
  let first := skipAt text p
  let typeAfter := fixedAfter text first "integer" true
  let attributeFirst := skipAt text (fixedAfter text typeAfter "'" false)
  let attributeAfter := nameAfter text attributeFirst
  ⟨first, typeAfter, attributeFirst, attributeAfter, fixedAfter text attributeAfter "(" false⟩

inductive Guard | hidden | noType | name | scalar | object | typeName | noAttribute | emptyAttribute | notImage | noProgress

def Guard.render : Guard → List String
  | .hidden => ["integer_hidden"]
  | .noType => expectedTokens "Type_After = 0"
  | .name => expectedTokens "Lookup_Name (Text, Names, First, Type_After) /= 0"
  | .scalar => expectedTokens "Scalar_Expressions.Lookup (Text, Scalar_Names, First, Type_After) /= 0"
  | .object => expectedTokens "Array_Bindings.Lookup (Text, Arrays, First, Type_After) /= 0"
  | .typeName => expectedTokens "Array_Bindings.Lookup_Type (Text, Arrays.Types, First, Type_After) /= 0"
  | .noAttribute => expectedTokens "Attribute_First = 0"
  | .emptyAttribute => expectedTokens "Attribute_After <= Attribute_First"
  | .notImage => expectedTokens "not Name_Is (Text, Attribute_First, Attribute_After, \"image\")"
  | .noProgress => expectedTokens "Start <= Position"

def Guard.test (text : Source) (ctx : ParseContext) (p : Nat) (h : Prefix) : Guard → Bool
  | .hidden => ctx.integerHidden text
  | .noType => decide (h.typeAfter = 0)
  | .name => decide (lookupName text ctx.names h.first h.typeAfter ≠ 0)
  | .scalar => decide (ScalarExpression.lookup text ctx.scalarNames h.first h.typeAfter ≠ 0)
  | .object => decide (ArrayBindings.lookup text ctx.arrayNames h.first h.typeAfter ≠ 0)
  | .typeName => decide (ArrayBindings.lookupType text ctx.arrayTypes h.first h.typeAfter ≠ 0)
  | .noAttribute => decide (h.attributeFirst = 0)
  | .emptyAttribute => decide (h.attributeAfter ≤ h.attributeFirst)
  | .notImage => !Named.nameIs text h.attributeFirst h.attributeAfter ("image".toList.map Char.toNat)
  | .noProgress => decide (h.start ≤ p)

def guards : List Guard := [.hidden, .noType, .name, .scalar, .object, .typeName, .noAttribute, .emptyAttribute, .notImage, .noProgress]

def finish (after : Nat) (value : FullResult) : Atom :=
  let lo := Integer.Image.Native.minimumLength value.bounds
  let hi := Integer.Image.Native.maximumLength value.bounds
  ⟨⟨after, 0, lo, hi, false, true, value.bounds.isEmpty, 0, 1, .singleton 1, ⟨lo, hi⟩⟩, value.reads⟩

/-- The underlying SPARK Image_Lengths helpers implement the mathematical
interval on every represented Integer domain, including the empty interval. -/
theorem finish_summary (after : Nat) (value : FullResult) (bounded : value.bounds.Bounded) :
    let atom := finish after value
    (⟨atom.minimumLength, atom.staticLength, 0, atom.emptyValue⟩ : LengthSummary) = .ofImage value.bounds := by
  dsimp only [finish]
  rw [Integer.Image.Native.minimumLength_eq _ bounded, Integer.Image.Native.maximumLength_eq _ bounded]
  cases empty : value.bounds.isEmpty <;> simp [LengthSummary.ofImage, empty]

def invalidAtom : Atom := ⟨invalidValue, noReads⟩

def read (text : Source) (ctx : ParseContext) (p : Nat) (integer : Nat → FullResult) : Atom :=
  let h := readPrefix text p
  if guards.any (Guard.test text ctx p h) then invalidAtom else
    let value := integer h.start
    let after := fixedAfter text value.after ")" false
    if after ≤ p then invalidAtom else finish after value

/-- Every hiding, attribute and progress check before the recursive Integer
call uses the very prefix recognized by the independent original grammar. -/
theorem prefix_iff (text : Source) (ctx : ParseContext) (p start : Nat) :
    ImagePrefixAt text ctx p start ↔ (guards.any (Guard.test text ctx p (readPrefix text p)) = false ∧
      (readPrefix text p).start = start) := by
  let h := readPrefix text p
  change ImagePrefixAt text ctx p start ↔ guards.any (Guard.test text ctx p h) = false ∧ h.start = start
  simp only [guards, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, Guard.test,
    decide_eq_false_iff_not, Classical.not_not, Nat.not_le, Bool.not_eq_false']
  constructor
  · intro head
    obtain ⟨typed, names, scalars, arrays, types⟩ := head.typed
    obtain ⟨present, advanced, image, finished⟩ := head.attributeName
    have equation : h.start = start := finished
    exact ⟨⟨head.visible, typed, names, scalars, arrays, types, present, advanced, image,
      by rw [equation]; exact head.advance⟩, equation⟩
  · rintro ⟨⟨hidden, typed, names, scalars, arrays, types, present, advanced, image, progress⟩, finished⟩
    exact ⟨hidden, ⟨typed, names, scalars, arrays, types⟩, ⟨present, advanced, image, finished⟩, finished ▸ progress⟩

/-- The outer operand contributes one slot regardless of its Integer's size.
Its full mask, watched alias, exact source cursor and length interval survive. -/
theorem accepted {text ctx p start after} (head : ImagePrefixAt text ctx p start)
    (integer : Nat → FullResult) (closed : fixedAfter text (integer start).after ")" false = after)
    (progress : p < after) : read text ctx p integer = finish after (integer start) := by
  obtain ⟨clear, pos⟩ := (prefix_iff ..).mp head
  simp only [read, clear, Bool.false_eq_true, ↓reduceIte, pos, closed, Nat.not_le.mpr progress]

noncomputable def reached (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (policy : NativeInput.Policy) (facts : ActiveFlow) (model : ActiveFlow → Flow) (bodies : Bodies)
    (lengths : ConditionGrammar file.prefixBytes) (p : Nat) : Atom :=
  read file.prefixBytes ctx p (NativeInput.callsAt file ctx catalog policy facts model bodies lengths).integer

/-- The recursive written grammar and the outer output helper both consume
one punctuation byte after the same trivia. -/
theorem fixed_of_symbol {text : Source} {p byte after} {word : String}
    (spelling : word.toList.map Char.toNat = [byte]) (unchanged : lowercase byte = byte)
    (readToken : ScalarExpression.SymbolAt text p byte after) : fixedAfter text p word false = after := by
  obtain ⟨active, bound, actual, finish⟩ := readToken
  have pos : p ≠ 0 := by rintro rfl; exact active rfl
  simp only [ScalarExpression.skip, pos, ↓reduceIte] at bound actual finish
  have len : word.toList.length = 1 := by simpa only [List.length_map, List.length_singleton] using congrArg List.length spelling
  apply ((punctuation_iff (by omega : 0 < word.toList.length)).mp ?_).1
  refine ⟨pos, ?_, ?_, ?_⟩
  · simp only [spelling, List.length_singleton]; omega
  · intro i
    have ix : i.val = 0 := by have n := i.isLt; simp only [spelling, List.length_singleton] at n; omega
    simp [spelling, ix, actual, unchanged]
  · simpa only [len] using finish

/-- The result is tied to the exact selected syntax, occurrence table, flow,
array policy and watched declaration, including nested calls in the Image. -/
theorem reached_original {file : OriginalFile} {ctx : ParseContext} {catalog : Visibility.Catalog}
    {policy : NativeInput.Policy} {facts model bodies lengths p start} {parsed : Parsed IntegerOperand} {b after}
    (h : ImagePrefixAt file.prefixBytes ctx p start)
    (original : ((reachedSource file ctx catalog policy.mask model bodies lengths).integer policy.mode facts).At start parsed)
    (checked : parsed.value.term.infer (checkAt (expressionActualOps (callerAt ctx)) parsed.value.entries bodies)
      (model facts) = some b)
    (closed : ScalarExpression.SymbolAt file.prefixBytes parsed.after 41 after) :
    reached file ctx catalog policy facts model bodies lengths p = finish after
      ⟨⟨parsed.after, b, parsed.value.term.readCount, parsed.value.term.sourceStatic ctx.scalarNames⟩,
       ReadEffects.complete ⟨ctx, catalog, policy.watch⟩ (.integer parsed.value.term) parsed.value.entries⟩ := by
  let r := (reachedSource file ctx catalog policy.mask model bodies lengths).integer policy.mode facts
  have source : r.read start = some parsed := (r.recognizes h.bounded).mpr original
  have extent := r.bounds h.bounded original
  have progress := Nat.lt_trans h.advance (Nat.lt_trans extent.1 (symbol_extent extent.2 closed).1)
  have count := ((reachedSource_unfold (file := file) (ctx := ctx) (catalog := catalog) (mask := policy.mask)
    (model := model) (bodies := bodies) (lengths := lengths)).1.integer policy.mode facts (Nat.zero_le _) h.bounded original).2
  have result := (congrArg (integerResult ⟨ctx, catalog, policy.watch⟩ bodies (model facts)) source).trans
    (integerResult_read _ _ _ _ _ (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) extent.1)) count checked)
  change (NativeInput.callsAt file ctx catalog policy facts model bodies lengths).integer start = _ at result
  unfold reached
  rw [accepted h _ (by rw [result]; exact fixed_of_symbol (by decide) (by decide) closed) progress, result]

/-- The same list of guards is interpreted above and rendered into the original
expression body. The argument association carries the exact reached policy. -/
def guardTokens : List String := List.intercalate ["or", "else"] (guards.map Guard.render)

def integerCall (start : String) : List String :=
  ["read_integer_expression", "(", "text", ",", start, ","] ++ (expectedTokens "Scalar_Names, Arrays => Arrays, Initials => Initials, Elaborating => Elaborating, Facts => Facts, Declaration_Count => Declaration_Count, Mask_First =>" ++
    expectedTokens "Policy.Mask.First, Mask_After => Policy.Mask.After, Array_Reads => Policy.Array_Reads, Exec_Context => Exec_Context, Catalog => Catalog, Watch => Policy.Watch)")

def bodyTokens :=
  (expectedTokens "declare First : constant Literal_Position := Skip_At (Text, Position); Type_After : constant Literal_Position := Take_Token (Text, First, Integer_Name);" ++
    expectedTokens "Attribute_First : constant Literal_Position := Skip_At (Text, Take_Token (Text, Type_After, Apostrophe)); Attribute_After : constant Literal_Position := Name_After" ++
    expectedTokens "(Text, Attribute_First); Start : constant Literal_Position := Take_Token (Text, Attribute_After, Left_Parenthesis); begin (if") ++
  guardTokens ++ expectedTokens "then Invalid_Value else (declare Value : constant Scalar_Expressions.Expression_Result :=" ++
  integerCall "start" ++ (expectedTokens "; Following : constant Literal_Position := Take_Token (Text, Value.After, Right_Parenthesis); begin (if Following <= Position then Invalid_Value else (After =>" ++
    expectedTokens "Following, Value_First => 0, Minimum_Length => Image_Lengths.Minimum_Length (Value.Bounds), Static_Length => Image_Lengths.Maximum_Length (Value.Bounds)," ++
    expectedTokens "Dynamic_Seen => False, Nonliteral_Seen => True, Empty_Value => Scalars.Is_Empty (Value.Bounds), Reference => 0, Operands => 1, Reads => Value.Reads, First_Index =>" ++
    expectedTokens "Scalars.Singleton (1), Last_Index => (Scalars.Value (Image_Lengths.Minimum_Length (Value.Bounds)), Scalars.Value (Image_Lengths.Maximum_Length (Value.Bounds)))))))")

def header := (expectedTokens "(Text : String; Position : Literal_Position; Names : Binding_Environment; Scalar_Names : Scalar_Expressions.Environment; Integer_Hidden : Boolean; Arrays :" ++
    expectedTokens "Array_Bindings.Metadata; Initials : Array_Bindings.Element_Array; Elaborating : Boolean; Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count :" ++
    expectedTokens "Scalar_Expressions.Binding_Count := 0; Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions; Policy : Input_Policy :=" ++
    expectedTokens "Ordinary_Input) return Value_Result")

structure Checked (tokens : List String) : Prop where
  header : functionHeader "image_at" "is" tokens = some ImageAtom.header
  body : Source.expressionBody "image_at" tokens = some bodyTokens

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText.ImageAtom
