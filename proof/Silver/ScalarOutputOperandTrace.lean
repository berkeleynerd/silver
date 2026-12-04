module

public import Silver.ScalarOutputStatementReading
public import Silver.ScalarOutputTextTrace

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
open Compose Initializers Predicate ScalarReadEffects
open ScalarExpression (SymbolAt)

def textReads (origin : ReadEffects.Context) (v : Parsed TextReading) : ReadEffect :=
  unionReads (ReadEffects.text origin v.value.term.term)
    (ReadEffects.collect (v.value.entries.map (ReadEffects.arguments origin)))

theorem textReads_concat (origin : ReadEffects.Context) (left right : Parsed TextReading) :
    textReads origin (left.binary TextReading.concatenate right) =
      unionReads (textReads origin left) (textReads origin right) := by
  simp only [textReads, Parsed.binary, TextReading.concatenate, ReadEffects.text, List.map_append,
    ReadEffects.collect, collectReads_append]
  rw [unionReads_assoc, ← unionReads_assoc _ _ (collectReads _), unionReads_comm
    (ReadEffects.text origin right.value.term.term) (collectReads _), unionReads_assoc, unionReads_assoc]

/-- A native flat scan distinguishes a parenthesized primary from an
unparenthesized sequence. An ampersand takes a primary on its right. -/
inductive TextPart | primary | sequence

/-- Each leaf pairs the same original cursor and end with its observed native
atom. The enclosing table is used when checking that leaf's executed calls. -/
inductive TextTree {text : Source} (ctx : ParseContext) (g : Grammar text IntegerOperand)
    (leaf : Parsed TextReading → NativeText.Atom → Prop) :
    TextPart → Nat → Parsed TextReading → List NativeText.Piece → Prop
  | atom {p v} (piece : NativeText.Piece) (noOpen : ¬ ∃ n, SymbolAt text p 40 n)
      (original : (textAtoms text ctx g .string).At p v)
      (position : piece.position = p) (after : piece.value.after = v.after)
      (accepted : leaf v piece.value) :
      TextTree ctx g leaf .primary p v [piece]
  | group {p opened v closed pieces} (opening : SymbolAt text p 40 opened)
      (child : TextTree ctx g leaf .sequence opened v pieces)
      (closing : SymbolAt text v.after 41 closed) :
      TextTree ctx g leaf .primary p (v.unary id closed) pieces
  | first {p v pieces} (child : TextTree ctx g leaf .primary p v pieces) :
      TextTree ctx g leaf .sequence p v pieces
  | append {p left right next a b} (front : TextTree ctx g leaf .sequence p left a)
      (joined : SymbolAt text left.after 38 next) (last : TextTree ctx g leaf .primary next right b) :
      TextTree ctx g leaf .sequence p (left.binary TextReading.concatenate right) (a ++ b)

abbrev Parts {text : Source} (ctx : ParseContext) (g : Grammar text IntegerOperand) (origin : ReadEffects.Context)
    (checker : Checker) (flow : Flow) :=
  TextTree ctx g (fun v atom =>
    v.value.term.term.inferLength (TextNames.ofBindings ctx.names) (callerAt ctx) checker flow =
      some atom.toValueResult.lengthSummary ∧ atom.reads = textReads origin v)

theorem TextTree.extent {text ctx g leaf kind p v pieces}
    (parts : TextTree (text := text) ctx g leaf kind p v pieces) (bound : p ≤ text.length + 1) :
    p < v.after ∧ v.after ≤ text.length + 1 := by
  induction parts with
  | atom _ _ original _ _ _ => exact (textAtoms _ _ _ .string).bounds bound original
  | group opening _ closed ih =>
    have openBounds := symbol_extent bound opening
    have inside := ih openBounds.2
    have ended := symbol_extent inside.2 closed
    exact ⟨Nat.lt_trans openBounds.1 (Nat.lt_trans inside.1 ended.1), ended.2⟩
  | first _ ih => exact ih bound
  | append _ joined _ il ir =>
    have left := il bound
    have delimiter := symbol_extent left.2 joined
    have right := ir delimiter.2
    exact ⟨Nat.lt_trans left.1 (Nat.lt_trans delimiter.1 right.1), right.2⟩

private abbrev primary {text : Source} (ctx : ParseContext) (g : Grammar text IntegerOperand) :=
  groups (textAtoms text ctx g .string) (textGrammar ctx g .string) id

private abbrev rest {text : Source} (ctx : ParseContext) (g : Grammar text IntegerOperand) :=
  TailAt (ampersands text) (primary ctx g) (fun _ => TextReading.concatenate)

private def ParsedPart {text : Source} (ctx : ParseContext) (g : Grammar text IntegerOperand)
    (kind : TextPart) (p : Nat) (v : Parsed TextReading) : Prop :=
  match kind with
  | .primary => (primary ctx g).At p v
  | .sequence => ∃ head, (primary ctx g).At p head ∧ ∀ final, rest ctx g v final → rest ctx g head final

private theorem close_part {text : Source} {ctx : ParseContext} {g : Grammar text IntegerOperand} {p v}
    (part : ParsedPart ctx g .sequence p v) (bound : p ≤ text.length + 1)
    (stop : ¬ ∃ n, SymbolAt text v.after 38 n) : (textGrammar ctx g .string).At p v := by
  obtain ⟨head, full, suffix⟩ := part
  have tail : rest ctx g v v := .stop (by rintro ⟨n, ⟨⟩, token⟩; exact stop ⟨n, token⟩)
  have one : (textLevel ctx g .string (textGrammar ctx g .string)).At p v := ⟨head, full, suffix _ tail⟩
  exact textDepth_complete g (text.length + 2) (text.length + 3) p (by omega) (Nat.le_refl _) bound one

private theorem TextTree.parsed {text ctx g leaf kind p v pieces}
    (parts : TextTree (text := text) ctx g leaf kind p v pieces) (bound : p ≤ text.length + 1) :
    ParsedPart ctx g kind p v := by
  induction parts with
  | atom _ noOpen original _ _ _ => exact .atom noOpen original
  | @group _ _ inner _ _ opening _ closing ih =>
    have stopped : ¬ ∃ n, SymbolAt text inner.after 38 n := by
      rintro ⟨_, amp⟩
      have ampByte := amp.2.2.1
      have closeByte := closing.2.2.1
      omega
    exact .grouped opening (close_part (ih (symbol_extent bound opening).2) (symbol_extent bound opening).2 stopped) closing
  | first _ ih => exact ⟨_, ih bound, fun _ tail => tail⟩
  | append left joined _ il ir =>
    obtain ⟨head, single, suffix⟩ := il bound
    have right := ir (symbol_extent (left.extent bound).2 joined).2
    exact ⟨head, single, fun _ tail => suffix _ (.next (op := ()) joined right tail)⟩

theorem TextTree.original {text ctx g leaf p v pieces}
    (parts : TextTree (text := text) ctx g leaf .sequence p v pieces) (bound : p ≤ text.length + 1)
    (stop : ¬ ∃ n, SymbolAt text v.after 38 n) : (textGrammar ctx g .string).At p v :=
  close_part (parts.parsed bound) bound stop

theorem Parts.accumulated {text ctx g origin checker flow kind p v pieces}
    (parts : Parts (text := text) ctx g origin checker flow kind p v pieces) (initial : NativeText.Accumulated) :
    ∃ length, v.value.term.term.inferLength (TextNames.ofBindings ctx.names) (callerAt ctx) checker flow = some length ∧
      pieces.foldl NativeText.Accumulated.add initial = ⟨initial.summary.add length, unionReads initial.reads (textReads origin v)⟩ := by
  induction parts generalizing initial with
  | atom piece _ _ _ _ accepted =>
    obtain ⟨size, mask⟩ := accepted
    exact ⟨_, size, by simp only [List.foldl_cons, List.foldl_nil, NativeText.Accumulated.add, mask]; rfl⟩
  | group _ _ _ ih => exact ih initial
  | first _ ih => exact ih initial
  | append _ _ _ il ir =>
    obtain ⟨a, first, before⟩ := il initial
    obtain ⟨b, last, after⟩ := ir _
    refine ⟨a.add b, ?_, ?_⟩
    · simp only [Parsed.binary, TextReading.concatenate, TextTerm.inferLength, first, last, Bind.bind, Option.bind]
    · rw [List.foldl_append, before, after, textReads_concat, LengthSummary.add_assoc, unionReads_assoc]

/-- The successful flat reader supplies the ordered native atoms. Once the
original leaf readings are recovered, the parser grammar, complete occurrence
table, total length and mask all agree at the statement boundary. -/
theorem OperandAt.of_parts {text : Source} {ctx : ParseContext} {g : Grammar text IntegerOperand}
    {catalog static flow p payload native read pieces}
    (trace : NativeText.Trace text ctx.elaborating read ⟨{position := p}, noReads⟩ pieces native)
    (parts : Parts ctx g ⟨ctx, catalog, none⟩ (checkAt (expressionActualOps (callerAt ctx)) payload.operand.value.entries static)
      flow .sequence p payload.operand pieces)
    (bound : p ≤ text.length + 1) (cursor : native.after = payload.operand.after)
    (stop : ¬ ∃ n, SymbolAt text payload.operand.after 38 n) :
    OperandAt ctx g catalog static flow p payload native := by
  obtain ⟨value, inferred, summed⟩ := parts.accumulated ⟨{}, noReads⟩
  have result := trace.accumulated.trans summed
  have summary := congrArg NativeText.Accumulated.summary result
  have mask := congrArg NativeText.Accumulated.reads result
  change summaryOf native.toExpressionResult = ({} : LengthSummary).add value at summary
  rw [LengthSummary.zero_add] at summary
  change native.reads = unionReads noReads (payload.reads ctx catalog) at mask
  have canonical : (payload.reads ctx catalog).Canonical := unionReads_canonical _ _
  rw [unionReads_empty_left _ canonical] at mask
  refine ⟨?_, cursor, mask⟩
  have read := ((textGrammar ctx g .string).recognizes bound).mpr (parts.original bound stop)
  simp only [readOperand, read, Bind.bind, Option.bind, inferred, summary]
  rfl

end Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
