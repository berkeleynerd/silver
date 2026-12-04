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


private theorem capture_read {term : IntegerOperand} {check : Checker} {flow : Flow} {b : Interval}
    (captured : captureInteger check flow .full term = some b) : term.infer check flow = some b ∧ b.isEmpty = false := by
  obtain ⟨a,inferred,finish⟩ := Option.bind_eq_some_iff.mp captured
  split at finish
  · rename_i good
    cases finish
    exact ⟨inferred,by simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp good).1⟩
  · contradiction

private theorem checked_integer {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) {p v bounds} (bounded : p ≤ text.length + 1) (source : g.At p v)
    (count : v.value.term.readCount ≤ ScalarExpression.maxOperands)
    (inferred : v.value.term.infer (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) flow = some bounds) :
    let raw := integerResult origin bodies flow (g.read p)
    raw.after = v.after ∧ raw.bounds = bounds ∧ raw.operands = v.value.term.readCount ∧
      raw.isStatic = v.value.term.sourceStatic origin.names.scalarNames := by
  have extent := (g.bounds bounded source).1
  rw [(g.recognizes bounded).mpr source, integerResult_read origin bodies flow _ _ (by omega) count inferred]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem slice {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand) (bodies : Bodies)
    (flow : Flow) (checker : Checker) {p nameEnd start sep after target info} {a b : Parsed IntegerOperand} {size : LengthSummary}
    (bounded : p ≤ text.length + 1) (name : TextNameAt text origin.names p nameEnd target info)
    (string : info.isCharacter = false) (fixed : info.dynamic = false) (opening : SymbolAt text nameEnd 40 start)
    (mark : GroupScan.contains text start .indexRange = true) (left : g.At start a) (range : PunctuationAt text a.after ".." sep)
    (right : g.At sep b) (closing : SymbolAt text b.after 41 after)
    (endpoints : sliceEndpointsAllowed text origin.names p a.value.term b.value.term = true)
    (count : textOperandCount (.slice target a.value.term b.value.term) ≤ maxExpressionOperands)
    (lowerTable : a.value.term.infer (checkAt (expressionActualOps (callerAt origin.names)) a.value.entries bodies) flow = a.value.term.infer checker flow)
    (upperTable : b.value.term.infer (checkAt (expressionActualOps (callerAt origin.names)) b.value.entries bodies) flow = b.value.term.infer checker flow)
    (length : (TextTerm.slice target a.value.term b.value.term).inferLength (TextNames.ofBindings origin.names.names)
      (callerAt origin.names) checker flow = some size) (capacity : size.staticLength ≤ maxSourceLength) :
    let integer := fun n => integerResult origin bodies flow (g.read n)
    ∃ estimate, Reading text (TextNames.ofBindings origin.names.names) (callerAt origin.names) checker flow p after
      (.slice target a.value.term b.value.term) (ValueAtom.read text origin.names p integer) estimate := by
  let integer := fun n => integerResult origin bodies flow (g.read n)
  have span := name.extent bounded
  have opened := symbol_extent span.2 opening
  have loSpan := g.bounds opened.2 left
  have mid := rangeAfter_extent loSpan.2 range
  have hiSpan := g.bounds mid.2 right
  have last := symbol_extent hiSpan.2 closing
  have base : (TextNames.ofBindings origin.names.names).fixed target = some (BindingInfo.objectBounds info) := by
    simp [TextNames.fixed,TextNames.ofBindings,name.typed,fixed]
  obtain ⟨estimate,checked,rfl⟩ := Option.map_eq_some_iff.mp length
  have selected := checked
  simp only [TextTerm.check,base,Option.bind_eq_bind,Option.bind_some] at selected
  obtain ⟨lo,capLo,rest⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨hi,capHi,finish⟩ := Option.bind_eq_some_iff.mp rest
  split at finish
  · rename_i inside
    cases finish
    obtain ⟨lower,nonemptyLo⟩ := capture_read capLo
    obtain ⟨upper,nonemptyHi⟩ := capture_read capHi
    change a.value.term.readCount + b.value.term.readCount + 1 ≤ maxExpressionOperands at count
    obtain ⟨lc,lb,ln,ls⟩ := checked_integer origin g bodies flow opened.2 left (by change _ ≤ maxExpressionOperands; omega) (lowerTable.trans lower)
    obtain ⟨hc,hb,hn,hs⟩ := checked_integer origin g bodies flow mid.2 right (by change _ ≤ maxExpressionOperands; omega) (upperTable.trans upper)
    change (integer start).after = a.after at lc
    change (integer sep).after = b.after at hc
    change (integer start).bounds = lo at lb
    change (integer sep).bounds = hi at hb
    obtain ⟨_, spelling⟩ := name.spelling
    obtain ⟨closed,absent⟩ := name_tokens bounded spelling
    let h := IndexedAtom.headAt text origin.names p
    obtain ⟨id,_,cursor,_⟩ := IndexedAtom.head_selected name fixed string opening (by omega)
      (element := false) (by simp [mark])
    have ready : h.target ≠ 0 ∧ h.info.isCharacter = false ∧ h.start ≠ 0 := by
      obtain ⟨_,row,_,_⟩ := IndexedAtom.head_selected name fixed string opening (by omega)
        (element := false) (by simp [mark])
      exact ⟨id ▸ name.positive,row ▸ string,cursor ▸ (by omega)⟩
    have route : ValueAtom.read text origin.names p integer = IndexedAtom.read text origin.names p false integer := by
      simp only [ValueAtom.read,ValueAtom.choose,ValueAtom.branches,ValueAtom.Branches.select,ValueAtom.Guard.test,
        ← show h = IndexedAtom.headAt text origin.names p from rfl, decide_eq_true_eq]
      have missing : (literalAt text h.first).after = 0 := absent
      simp [missing,ready]
    have safe : StringIndexing.sliceCheck info.firstIndex (BindingInfo.objectBounds info).length lo hi = true := inside
    have bounds := of_decide_eq_true safe
    have condition : ((!a.value.term.sourceStatic origin.names.scalarNames || !b.value.term.sourceStatic origin.names.scalarNames) &&
      guardedAt text origin.names.contextFirst p 0 false false) = false := by simpa only [sliceEndpointsAllowed, Bool.not_eq_true'] using endpoints
    have accepted : IndexedAtom.rejectsSlice text origin.names p after info (integer start) (integer sep) = false := by
      apply decide_eq_false
      change ¬(_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _)
      rw [lb,hb,ln,hn,ls,hs,condition]
      simp only [BindingInfo.objectBounds,StringObjectBounds.Bounds.length] at bounds
      simp only [nonemptyHi,Bool.false_eq_true,false_or]
      omega
    have data := IndexedAtom.slice_at integer name fixed string opening (by omega) mark (by rw [lc]; omega)
      (lb ▸ nonemptyLo) (lc ▸ range) (hc ▸ closing) accepted (by rw [lb,hb]; exact capacity)
    change ∃ _, Reading _ _ _ _ _ _ _ _ (ValueAtom.read text origin.names p integer) _
    rw [route,data]
    refine ⟨_,closed,rfl,?_,?_,congrArg (Option.map TextEstimate.length) checked,?_⟩
    · change (integer start).operands + (integer sep).operands + 1 = _
      rw [ln,hn]
      rfl
    · rw [show (IndexedAtom.sliceResult target after (integer start) (integer sep)).toValueResult =
        ⟨after,0,StringIndexing.sliceMinimum lo hi,StringIndexing.sliceMaximum lo hi,false,true,false,target,
          (integer start).operands + (integer sep).operands + 1,lo,hi⟩ by simp [IndexedAtom.sliceResult,lb,hb]]
      exact ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩
    · intro before
      simp [StringPrefixes.scan,StringPrefixes.leaf,checked]
  · contradiction

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.StringLeaf
