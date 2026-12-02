module

public import Silver.ScalarCallMixedStatements

@[expose] public section

/-! Determinacy of original basic-statement readings at one physical cursor.
The equalities concern syntax and the complete successor scan, independently
of safety or runtime argument values. -/
namespace Silver.ScalarFunctions.Occurrence.Mixed
open Compose Predicate ApplicationPackages Initializers

theorem Grammar.uniqueAt {text : Source} {α : Type} (g : Grammar text α) {p a b}
    (bounded : p ≤ text.length + 1) (first : g.At p a) (second : g.At p b) : a = b :=
  Option.some.inj (((g.recognizes bounded).mpr first).symm.trans
    ((g.recognizes bounded).mpr second))

theorem ArrayWrite.At.unique {file ctx catalog static lengths before a b}
    (first : ArrayWrite.At file ctx catalog static lengths before a)
    (second : ArrayWrite.At file ctx catalog static lengths before b) : a = b := by
  rcases a with ⟨item, index, value⟩
  rcases b with ⟨otherItem, otherIndex, otherValue⟩
  have itemEq : item = otherItem := first.target.trans second.target.symm
  cases itemEq
  have indexEq : index = otherIndex := Option.some.inj (first.index.symm.trans second.index)
  cases indexEq
  have valueEq : value = otherValue := Option.some.inj (first.value.symm.trans second.value)
  cases valueEq
  rfl

theorem Rejection.At.unique {file ctx before after other}
    (first : Rejection.At file ctx before after) (second : Rejection.At file ctx before other) :
    after = other := first.result.trans second.result.symm

theorem OutputStatement.Op.kind_injective : Function.Injective OutputStatement.Op.kind := by
  intro a b same
  cases a <;> cases b <;> first | rfl | cases same

theorem OutputStatement.At.payload_unique {file ctx catalog static lengths before a b after other}
    (first : OutputStatement.At file ctx catalog static lengths before a after)
    (second : OutputStatement.At file ctx catalog static lengths before b other) : a = b := by
  rcases a with ⟨op, operand⟩
  rcases b with ⟨otherOp, otherOperand⟩
  cases first with
  | step native _ selected _ _ read _ =>
    cases second with
    | step otherNative _ otherSelected _ _ otherRead _ =>
      have same : op = otherOp := OutputStatement.Op.kind_injective
        (selected.symm.trans otherSelected)
      cases same
      have sameOperand : operand = otherOperand :=
        congrArg Prod.fst (Option.some.inj (read.reading.symm.trans otherRead.reading))
      cases sameOperand
      rfl

theorem OutputStatement.At.successor {file ctx catalog static lengths before payload after}
    (source : OutputStatement.At file ctx catalog static lengths before payload after) :
    after = {before with
      scan := {before.scan with
        position := tokenAfter file.prefixBytes
          (tokenAfter file.prefixBytes payload.operand.after (.symbol ")")) (.symbol ";")
        output := true}
      reads := PackageBindings.stateUnion before.reads (payload.reads ctx catalog).stateReads} := by
  cases source with
  | step native _ _ _ _ operand accepted =>
    have allowed : OutputStatement.denied (payload.op.start file.prefixBytes ctx before.scan) native = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      apply accepted
      simp only [OutputStatement.finish, bad, ↓reduceIte, Basic.invalid, invalidBody]
    have advance : ¬(bodyToken file.prefixBytes
        (OutputStatement.updated file.prefixBytes before native).scan (.symbol ";")).position ≤ before.scan.position := by
      intro stalled
      apply accepted
      simp only [OutputStatement.finish, allowed, Bool.false_eq_true, ↓reduceIte,
        Basic.finish, stalled, Basic.invalid, invalidBody]
    simp only [OutputStatement.updated, bodyToken, operand.cursor] at advance
    simp only [OutputStatement.finish, allowed, Bool.false_eq_true, ↓reduceIte,
      Basic.finish, OutputStatement.updated, bodyToken, operand.cursor, operand.mask, advance]

theorem OutputStatement.At.unique {file ctx catalog static lengths before a b after other}
    (first : OutputStatement.At file ctx catalog static lengths before a after)
    (second : OutputStatement.At file ctx catalog static lengths before b other) :
    a = b ∧ after = other := by
  have same := first.payload_unique second
  cases same
  exact ⟨rfl, first.successor.trans second.successor.symm⟩

end Silver.ScalarFunctions.Occurrence.Mixed

namespace Silver.ScalarFunctions.Initializers

theorem ResolvedTextName.unique {text ctx p} (a b : ResolvedTextName text ctx p) : a = b := by
  rcases a with ⟨after, target, info, source⟩
  rcases b with ⟨otherAfter, otherTarget, otherInfo, otherSource⟩
  obtain ⟨bytes, named⟩ := source.spelling
  obtain ⟨otherBytes, otherNamed⟩ := otherSource.spelling
  have endEq := (Named.identifier_unique named otherNamed).2
  cases endEq
  have targetEq : target = otherTarget := source.selected.symm.trans otherSource.selected
  cases targetEq
  have infoEq : info = otherInfo := Option.some.inj (source.typed.symm.trans otherSource.typed)
  cases infoEq
  rfl

end Silver.ScalarFunctions.Initializers

namespace Silver.ScalarFunctions.Occurrence.Mixed.TextAssignment
open Compose Predicate ApplicationPackages Initializers OutputStatement

theorem AddressAt.unique {file} {s : Site file} {name a b}
    (bounded : s.before.scan.position ≤ file.prefixBytes.length + 1)
    (first : AddressAt s name a) (second : AddressAt s name b) : a = b := by
  cases first with
  | whole string plain =>
    cases second with
    | whole => rfl
    | character typed => cases string.symm.trans typed
    | element index =>
      exact False.elim (no_symbol_of_fixed (by decide) (by decide) plain ⟨_, index.head.openAt⟩)
  | character typed =>
    cases second with
    | whole string => cases string.symm.trans typed
    | character => rfl
    | element index => cases index.head.string.symm.trans typed
  | @element c lo stop index =>
    cases second with
    | whole _ plain =>
      exact False.elim (no_symbol_of_fixed (by decide) (by decide) plain ⟨_, index.head.openAt⟩)
    | character typed => cases index.head.string.symm.trans typed
    | @element d otherLo otherStop otherIndex =>
      have starts : c.start = d.start := index.start.trans otherIndex.start.symm
      have startBound := (symbol_extent (name.source.extent bounded).2 index.head.openAt).2
      rw [← index.start] at startBound
      have original := otherIndex.index.source
      rw [← starts] at original
      have parsed := s.grammar.uniqueAt startBound index.index.source original
      have components : c = d := by
        cases c
        cases d
        cases starts
        cases parsed
        rfl
      cases components
      rfl

theorem At.unique {file} {s : Site file} {a b after other}
    (bounded : s.before.scan.position ≤ file.prefixBytes.length + 1)
    (first : At s a after) (second : At s b other) : a = b ∧ after = other := by
  cases first with
  | step name form value _ _ address _ limit original _ _ =>
    cases second with
    | step otherName otherForm otherValue _ _ otherAddress _ _ otherOriginal _ _ =>
      have names := name.unique otherName
      cases names
      have forms := address.unique bounded otherAddress
      cases forms
      have values := (textGrammar s.ctx s.grammar form.kind).uniqueAt limit original otherOriginal
      cases values
      exact ⟨rfl, rfl⟩

end Silver.ScalarFunctions.Occurrence.Mixed.TextAssignment

namespace Silver.ScalarFunctions.Occurrence.Mixed.Statements
open Compose Predicate ApplicationPackages Initializers

private def dispatchTag : BasicKind → Nat
  | .null => 0
  | .reject => 1
  | .scalarAssignment | .booleanAssignment => 2
  | .arrayAssignment | .booleanArrayAssignment => 3
  | .assignment => 4
  | .output | .put => 5

private def Statement.tag : Statement → Nat
  | .null => 0
  | .reject => 1
  | .assignment _ _ => 2
  | .arrayAssignment _ => 3
  | .textAssignment _ => 4
  | .output _ => 5

private theorem output_tag (op : OutputStatement.Op) : dispatchTag op.kind = 5 := by
  cases op <;> rfl

private theorem StepAt.tag {file ctx catalog static lengths before item after}
    (source : StepAt file ctx catalog static lengths before item after) :
    dispatchTag (basicKind file.prefixBytes ctx before.scan) = item.tag := by
  cases source with
  | null _ selected _ => rw [selected]; rfl
  | reject source => rw [source.selected]; rfl
  | @assignment rhs _ selected =>
    rw [selected]
    cases rhs <;> rfl
  | @arrayAssignment r _ selected =>
    rw [selected]
    simp only [ArrayWrite.Reading.kind, Statement.tag]
    split <;> rfl
  | textAssignment source =>
    cases source with
    | step _ _ _ selected => rw [selected]; rfl
  | output source =>
    cases source with
    | step _ _ selected =>
      rw [selected]
      exact output_tag _

/-- At a fixed original cursor and fixed reader family, the basic statement
and the complete successor scan are determined by the original bytes. -/
theorem StepAt.unique {file ctx catalog static lengths before item other after finish}
    (first : StepAt file ctx catalog static lengths before item after)
    (second : StepAt file ctx catalog static lengths before other finish) :
    item = other ∧ after = finish := by
  have tags := first.tag.symm.trans second.tag
  cases first <;> cases second <;> simp only [Statement.tag] at tags
  all_goals try contradiction
  case null.null => exact ⟨rfl, rfl⟩
  case reject.reject one two => exact ⟨rfl, one.unique two⟩
  case assignment.assignment left _ _ one _ bound _ _ _ _ right _ _ two _ _ _ _ _ _ =>
    have same : left = right := Assignments.At.unique bound one two
    cases same
    exact ⟨rfl, rfl⟩
  case arrayAssignment.arrayAssignment left _ _ one _ _ _ right _ _ two _ _ _ =>
    have same : left = right := ArrayWrite.At.unique one two
    cases same
    exact ⟨rfl, rfl⟩
  case textAssignment.textAssignment left ready one right _ two =>
    obtain ⟨same, ends⟩ := TextAssignment.At.unique ready.bounded one two
    exact ⟨congrArg Statement.textAssignment same, ends⟩
  case output.output left _ _ _ one right _ _ _ two =>
    obtain ⟨same, ends⟩ := OutputStatement.At.unique one two
    exact ⟨congrArg Statement.output same, ends⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Statements
