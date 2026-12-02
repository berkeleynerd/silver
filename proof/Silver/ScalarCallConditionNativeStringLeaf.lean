module

public import Silver.ScalarCallConditionNativeStringGeometry
public import Silver.ScalarCallConditionNativeStringTables
public import Silver.ProcedureNameTerminals

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.StringLeaf
open Compose Initializers Integer Predicate NativeText ScalarReadEffects ScalarExpression.Native
open ScalarExpression (SymbolAt)

/-- A checked source leaf supplies its exact physical cursor, budget and
intervals, with the caller's checker at its embedded Integer occurrences. -/
structure Reading (text : Source) (names : TextNames) (caller : Caller) (checker : Checker) (flow : Flow)
    (p after : Nat) (term : TextTerm) (raw : Atom) (estimate : TextEstimate) : Prop where
  noOpen : fixedAfter text p "(" false = 0
  cursor : raw.after = after
  operands : raw.operands = textOperandCount term
  shape : LeafEstimate raw.toValueResult estimate
  length : term.inferLength names caller checker flow = some estimate.length
  scan : ∀ before, StringPrefixes.scan names caller checker flow term before = StringPrefixes.extend before estimate

theorem no_open {text : Source} {p : Nat} (bound : p ≤ text.length + 1) (byte : Cursor.byteAt text (skipAt text p) ≠ 40) :
    fixedAfter text p "(" false = 0 := by
  apply Classical.byContradiction
  intro has
  have token : SymbolAt text p 40 _ := OutputStatement.symbol_of_fixed (by decide) (by decide) bound rfl has
  exact byte token.2.2.1

private theorem name_tokens {text : Source} {p after : Nat} {bytes : Source}
    (bound : p ≤ text.length + 1) (spelling : Named.IdentifierAt text (skipAt text p) bytes after) :
    fixedAfter text p "(" false = 0 ∧ (literalAt text (skipAt text p)).after = 0 := by
  have letter : Named.letter (Cursor.byteAt text (skipAt text p)) = true := by cases spelling; assumption
  simp only [Named.letter, decide_eq_true_eq] at letter
  refine ⟨no_open bound (by omega), ?_⟩
  unfold literalAt
  rw [ite_eq_right (by rintro ⟨_, _, b, _⟩; omega)]
  rfl

theorem quoted {text : Source} (ctx : ParseContext) (caller : Caller) (checker : Checker) (flow : Flow)
    (integer : Nat → FullResult) {p after : Nat} {bytes : Source} (bound : p ≤ text.length + 1)
    (began : skipAt text p ≠ 0) (quote : Cursor.byteAt text (skipAt text p) = 34)
    (literal : Output.LiteralAt text (skipAt text p + 1) bytes after) (cap : bytes.length ≤ maxSourceLength) :
    ∃ estimate, Reading text (TextNames.ofBindings ctx.names) caller checker flow p after (.literal bytes)
      (ValueAtom.read text ctx p integer) estimate := by
  have span := Output.literalAt_bounds literal
  have endAt := Output.literalAt_complete literal
  have room : skipAt text p ≤ text.length := by omega
  have pos : after ≠ 0 := by omega
  have litAt : literalAt text (skipAt text p) = ⟨after,skipAt text p+1,bytes.length,bytes.length,false,false,false,0,1,
      .singleton 1,.singleton bytes.length⟩ := by
    rw [literalAt, ite_eq_left ⟨began,room,quote,endAt ▸ pos⟩, endAt, Guarded.literalLength_decodes literal]
  have selected : ValueAtom.read text ctx p integer = ⟨literalAt text (skipAt text p),noReads⟩ := by
    simp [ValueAtom.read, ValueAtom.choose, ValueAtom.branches, ValueAtom.Branches.select, ValueAtom.Guard.test,
      IndexedAtom.headAt, litAt, pos]
  rw [selected,litAt]
  have printable := List.all_eq_true.mpr span.2.2
  refine ⟨.fixed (.canonical bytes.length), no_open bound (by omega), rfl, rfl, ?_, ?_, ?_⟩
  · refine ⟨?_, fun _ => ⟨rfl,rfl⟩⟩
    simp [TextEstimate.fixed, StringObjectBounds.Bounds.canonical_length, LengthSummary.ofExact, Bindings.Bound.summary,
      ValueResult.lengthSummary]
  · simp [TextTerm.inferLength, TextTerm.check, printable, cap]
  · intro before
    simp [StringPrefixes.scan,StringPrefixes.leaf,TextTerm.check,printable,cap]

theorem reference {text : Source} (ctx : ParseContext) (caller : Caller) (checker : Checker) (flow : Flow)
    (integer : Nat → FullResult) {p after target info} (bound : p ≤ text.length + 1)
    (name : TextNameAt text ctx p after target info) (str : info.isCharacter = false) (plain : fixedAfter text after "(" false = 0)
    (metadata : NamesBoundsValid ctx.names) :
    ∃ estimate, Reading text (TextNames.ofBindings ctx.names) caller checker flow p after (.reference target)
      (ValueAtom.read text ctx p integer) estimate := by
  let h := IndexedAtom.headAt text ctx p
  obtain ⟨_, spelling⟩ := name.spelling
  obtain ⟨closed, absent⟩ := name_tokens bound spelling
  obtain ⟨endName,id,row⟩ := OutputStatement.resolved_fields (⟨after,target,info,name⟩ : ResolvedTextName text ctx p)
  change info = h.info at row
  have ready : h.target ≠ 0 ∧ h.info.isCharacter = false ∧ ScalarExpression.lookup text ctx.scalarNames h.first h.after = 0 :=
    ⟨id ▸ name.positive,row ▸ str,endName ▸ name.unmasked⟩
  have noSubscript : h.start = 0 := by change fixedAfter text h.after "(" false = 0; rw [← endName,plain]
  have selected : ValueAtom.read text ctx p integer = ValueAtom.reference h := by
    simp only [ValueAtom.read,ValueAtom.choose,ValueAtom.branches,ValueAtom.Branches.select,ValueAtom.Guard.test,
      ← show h = IndexedAtom.headAt text ctx p from rfl, decide_eq_true_eq]
    have missing : (literalAt text h.first).after = 0 := absent
    simp [missing,noSubscript,ready]
  rw [selected]
  let dom : TextDomain := if info.dynamic then .argument else .fixed (BindingInfo.objectBounds info)
  have eval : (TextTerm.reference target).check (TextNames.ofBindings ctx.names) caller checker flow = some dom.estimate := by
    simp [TextTerm.check,TextNames.ofBindings,name.typed,dom]
  refine ⟨dom.estimate,closed,endName.symm,rfl,?_,congrArg (Option.map TextEstimate.length) eval,?_⟩
  · have valid := metadata _ _ name.typed
    cases dynamic : info.dynamic with
    | true =>
      have n := BindingInfo.dynamicLength_of_fixedBounds valid.2.2 dynamic
      refine ⟨?_,?_⟩
      · simp [dom,dynamic,TextDomain.estimate,TextEstimate.dynamic,ValueAtom.reference,←row,ValueResult.lengthSummary,
          LengthSummary.ofExact,Bindings.Bound.summary,n]
      · simp [ValueAtom.reference,←row,dynamic]
    | false =>
      refine ⟨?_,?_⟩
      · simp [dom,dynamic,TextDomain.estimate,TextEstimate.fixed,ValueAtom.reference,←row,ValueResult.lengthSummary,
          LengthSummary.ofExact,Bindings.Bound.summary,BindingInfo.boundsValid_length valid dynamic]
      · simp [dom,dynamic,TextDomain.estimate,TextEstimate.fixed,ValueAtom.reference,←row,BindingInfo.objectBounds]
  · intro before
    simp [StringPrefixes.scan,StringPrefixes.leaf,eval]


theorem image {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand) (bodies : Bodies)
    (flow : Flow) (checker : Checker) {p start after : Nat} {v : Parsed IntegerOperand} {length : LengthSummary}
    (bound : p ≤ text.length + 1) (head : ImagePrefixAt text origin.names p start) (child : g.At start v)
    (close : SymbolAt text v.after 41 after) (count : v.value.term.readCount ≤ ScalarExpression.maxOperands)
    (agree : v.value.term.infer (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) flow =
      v.value.term.infer checker flow) (size : (TextTerm.image v.value.term).inferLength (TextNames.ofBindings origin.names.names)
      (callerAt origin.names) checker flow = some length) :
    let integer := fun n => integerResult origin bodies flow (g.read n)
    ∃ estimate, Reading text (TextNames.ofBindings origin.names.names) (callerAt origin.names) checker flow p after
      (.image v.value.term) (ValueAtom.read text origin.names p integer) estimate := by
  let integer := fun n => integerResult origin bodies flow (g.read n)
  let h := IndexedAtom.headAt text origin.names p
  let first := skipAt text p
  let typeEnd := fixedAfter text first "integer" true
  obtain ⟨present, unnamed, _, _, _⟩ := head.typed
  have firstBound : first ≤ text.length + 1 := (ScalarExpression.skip_bounds text p bound).2
  have firstPos : first ≠ 0 := by intro zero; change typeEnd ≠ 0 at present; exact present (by simp [typeEnd,zero,fixedAfter])
  obtain ⟨bytes, word⟩ := fixedWord_identifier firstBound (word := "integer") (by decide) (by decide) present
  change Named.IdentifierAt text (skipAt text (skipAt text p)) bytes typeEnd at word
  rw [skipAt_idempotent] at word
  have endName : nameAfter text first = typeEnd := by
    rw [nameAfter, ite_eq_right firstPos]
    exact Named.identifierEnd_complete word
  have absentId : h.target = 0 := by change lookupName text origin.names.names first (nameAfter text first) = 0; rwa [endName]
  obtain ⟨closed,absent⟩ := name_tokens bound word
  have route : ValueAtom.read text origin.names p integer = ImageAtom.read text origin.names p integer := by
    simp only [ValueAtom.read,ValueAtom.choose,ValueAtom.branches,ValueAtom.Branches.select,ValueAtom.Guard.test,
      ← show h = IndexedAtom.headAt text origin.names p from rfl, decide_eq_true_eq]
    have missing : (literalAt text h.first).after = 0 := absent
    simp [missing,absentId]
  have childSpan := g.bounds head.bounded child
  have endSpan := symbol_extent childSpan.2 close
  obtain ⟨bounds,childOk,rfl⟩ := Option.map_eq_some_iff.mp size
  have raw := integerResult_read origin bodies flow v bounds (by omega) count (agree.trans childOk)
  rw [← (g.recognizes head.bounded).mpr child] at raw
  have cursor : (integer start).after = v.after := congrArg (fun x : FullResult => x.after) raw
  have interval : (integer start).bounds = bounds := congrArg (fun x : FullResult => x.bounds) raw
  have accepted := ImageAtom.accepted head integer (cursor ▸ ImageAtom.fixed_of_symbol (word := ")") (by decide) (by decide) close)
    (Nat.lt_trans head.advance (Nat.lt_trans childSpan.1 endSpan.1))
  change ∃ _, Reading _ _ _ _ _ _ _ _ (ValueAtom.read text origin.names p integer) _
  rw [route,accepted]
  let sz := LengthSummary.ofImage bounds
  let estimate : TextEstimate := ⟨sz,.singleton 1,⟨sz.minimumLength,sz.staticLength⟩⟩
  have bounded : (integer start).bounds.Bounded := interval ▸ OutputStatement.inferred_bounded childOk
  have same := ImageAtom.finish_summary after (integer start) bounded
  rw [interval] at same
  refine ⟨estimate,closed,rfl,rfl,?_,?_,?_⟩
  · refine ⟨same.symm,?_⟩
    intro _
    exact ⟨rfl, congrArg (fun s : LengthSummary => (⟨s.minimumLength,s.staticLength⟩ : Interval)) same.symm⟩
  · simp [TextTerm.inferLength,childOk,estimate,sz]
  · intro before
    simp [StringPrefixes.scan,StringPrefixes.leaf,childOk,estimate,sz]

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.StringLeaf
