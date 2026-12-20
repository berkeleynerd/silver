import Silver.ValueObject713

namespace Silver.Dispatch713
open Gaps ReportMatch Defining Compose ScalarFunctions ScalarFunctions.Occurrence
open ScalarFunctions.Occurrence.Mixed

def initialLetter (k : Template) := ((formalName k).toList[0]'(by cases k <;> decide)).toNat

theorem initialLetter_eq (k) : initialLetter k = 115 ∨ initialLetter k = 120 := by
  cases k <;> decide

theorem canonical {k rows t i} (src : Script k rows t)
    (slot : (tokens k)[i]? = some (ascii (formalName k))) :
    let p := skipAt t (cursor rows i)
    let q := cursor rows (i+1)
    0 < p ∧ p < q ∧ Named.canonicalName t p q = ascii (formalName k) := by
  have kind : true = (ascii (formalName k)).head?.any part := by cases k <;> decide
  have pattern : Predicate.IdentifierPattern ((formalName k).toList.map Char.toNat) = true := by
    cases k <;> decide
  have hit := src.hit slot kind
  obtain ⟨raw, parsed⟩ := Predicate.fixedIdentifier_source (src.bound i) pattern hit
  have start := Nat.pos_of_ne_zero (Predicate.fixedAfter_fields (src.bound i) hit).1
  have comparison := Expressions.nameIs_fixedAfter_of_identifier t _ _ raw (formalName k) start parsed
  rw [Predicate.fixedAfter_skipped (src.bound i), src.token slot kind] at comparison
  have name := comparison.trans (decide_eq_true (Eq.refl _))
  have next := (Predicate.fixedAfter_fields (src.bound i) hit).2.2.2
  rw [src.token slot kind] at next
  have width : 0 < (formalName k).toList.length := by cases k <;> decide
  have advance : skipAt t (cursor rows i) < cursor rows (i+1) := by omega
  exact ⟨start, advance, (Named.nameIs_iff t _ _ _ start (Nat.le_of_lt advance) (src.bound _)).mp name⟩

structure FormalUse (t : Source) (ctx : Predicate.ParseContext) (p q code : Nat) : Prop where
  start : Starts t p code
  id : code = 115 ∨ code = 120
  endpoint : nameAfter t (skipAt t p) = q
  positive : q ≠ 0
  ref : QualifiedNames.read t p = ⟨skipAt t p, q, 0, 0⟩
  target : ScalarExpression.lookup t ctx.scalarNames (skipAt t p) q = 1
  mask : ctx.maskFirst = 0

theorem formalUse {k rows t i f bounds ctx n} (src : Script k rows t)
    (marked : (marks 0 rows)[24]? = some f)
    (body : BodyContext f bounds ctx)
    (slot : (tokens k)[i]? = some (ascii (formalName k)))
    (next : lowercase (Cursor.byteAt t (skipAt t (cursor rows (i+1)))) = n)
    (notDot : n ≠ 46) : FormalUse t ctx (cursor rows i) (cursor rows (i+1)) (initialLetter k) := by
  have kind : true = (ascii (formalName k)).head?.any part := by cases k <;> decide
  have alpha : letters (ascii (formalName k)) = true := by cases k <;> decide
  have pattern : Predicate.IdentifierPattern (ascii (formalName k)) = true := by cases k <;> decide
  have orig := (slots k).2.2.2.1
  obtain ⟨pos, progress, old⟩ := canonical src orig
  obtain ⟨first, later, current⟩ := canonical src slot
  have same := (Named.equalName_iff t _ _ _ _ pos (Nat.le_of_lt progress) (src.bound _) first
    (Nat.le_of_lt later) (src.bound _)).mpr (old.trans current.symm)
  have spans : skipAt t (cursor rows 24) = f.first ∧ cursor rows 25 = f.first + f.count := by
    obtain ⟨_, h, rfl⟩ := src.original
    obtain ⟨a, _, b⟩ := Gaps.name h orig kind.symm alpha marked
    exact ⟨a, b⟩
  change Named.equalName t (skipAt t (cursor rows 24)) (cursor rows 25) _ _ = true at same
  rw [spans.1, spans.2] at same
  refine ⟨src.starts slot kind (by cases k <;> decide), initialLetter_eq k,
    src.identifier slot kind.symm alpha, Nat.succ_ne_zero _, src.simple slot kind pattern next notDot,
    ?_, body.mask⟩
  have live : ¬ (skipAt t (cursor rows i) = 0 ∨ cursor rows (i+1) ≤ skipAt t (cursor rows i)) := by omega
  rw [body.scalars]
  simp only [ScalarExpression.lookup, List.length_cons, List.length_nil, Nat.zero_add,
    ScalarExpression.lookupFrom, ite_eq_right live]
  change (if Named.equalName t f.first (f.first + f.count) (skipAt t (cursor rows i))
      (cursor rows (i+1)) && QualifiedNames.qualifierMatches t 0 0 0 0 then 1 else 0) = 1
  rw [same]
  rfl

theorem FormalUse.skipped {t c p q n} (u : FormalUse t c p q n) :
    FormalUse t c (ScalarExpression.skip t p) q n := by
  have stable : skipAt t (ScalarExpression.skip t p) = skipAt t p := QualifiedNames.skip_idempotent ..
  refine ⟨u.start.stable, u.id, ?_, u.positive, ?_, ?_, u.mask⟩
  · rw [stable]; exact u.endpoint
  · rw [stable, show ScalarExpression.skip = QualifiedNames.skip from rfl, QualifiedNames.read_skipped]
    exact u.ref
  · rw [stable]; exact u.target

theorem FormalUse.notNumber {t c p q n} (u : FormalUse t c p q n) :
    (ScalarLiteral.read t (ScalarExpression.skip t p)).after = 0 := by
  apply (ScalarExpression.noInteger_iff t _ (Nat.le_succ_of_le u.start.2.2)).mp
  rintro ⟨_, _, number⟩
  have bad : ∀ {v endPos}, ScalarLiteral.NumeralAt t 10 (ScalarExpression.skip t p) v endPos → False := by
    intro _ _ numeral
    have limit := (ScalarLiteral.numeral_first_digit numeral).2
    have head := u.start.1
    have kind := u.id
    unfold ScalarLiteral.digitValue at limit
    unfold lowercase at head
    split at limit
    · split at head <;> omega
    split at limit <;> first | omega | split at limit <;> omega
  have reject : ∀ {v b a}, ScalarLiteral.MantissaAt t (ScalarExpression.skip t p) v b a → False := by
    intro _ _ _ m
    cases m with
    | decimal base _ | based base => exact bad base
  cases number with | literal mantissa => exact reject mantissa

def variableAt (q : Nat) := scalarAtom ⟨q, .name 1⟩

theorem FormalUse.leaf {file : OriginalFile} {ctx p q n}
    (u : FormalUse file.prefixBytes ctx p q n)
    (bounded : p ≤ file.prefixBytes.length + 1) (cat r mode) :
    (primary file ctx cat ⟨0,0⟩ r mode).At p (variableAt q) := by
  let t := file.prefixBytes
  have kind := u.id
  have named : ScalarExpression.readReference t (ScalarExpression.skip t p) =
      ⟨skipAt t p, q, 0, 0⟩ := (QualifiedNames.read_skipped t p).trans u.ref
  have target : ScalarExpression.lookup t ctx.scalarNames (skipAt t p) q 0 0 = 1 := u.target
  have notCall : integerCallGuard file ctx cat ⟨0,0⟩ ctx.scalarNames p = false := by
    dsimp only [integerCallGuard]
    rw [named]
    simp only [t, u.target, Nat.one_ne_zero, false_and, and_false, decide_false]
  have extra : extraMask t ⟨ctx.maskFirst, ctx.maskAfter⟩ p = false := by
    simp [extraMask, QualifiedNames.masked, u.mask]
  have name : ScalarExpression.atom t p ctx.scalarNames 0 0 false = some ⟨q, .name 1⟩ := by
    have unsigned := u.start.unsigned (by omega) (by omega)
    change ¬ (Cursor.byteAt t (ScalarExpression.skip t p) = 43 ∨
      Cursor.byteAt t (ScalarExpression.skip t p) = 45) at unsigned
    have good : ¬ (ScalarExpression.skip t p = 0 ∨ ScalarExpression.skip t p > t.length) :=
      not_or.mpr ⟨u.start.2.1, Nat.not_lt_of_ge u.start.2.2⟩
    have number : (ScalarLiteral.read t (ScalarExpression.skip t p)).after = 0 := u.notNumber
    simp [ScalarExpression.atom, good, unsigned, number, named, target, QualifiedNames.masked]
  exact GroupAt.atom (u.start.noOpen (by omega))
    (PrimaryAt.leaf notCall (ElementAt.leaf ⟨extra, ObjectAt.ordinary (ScalarExpression.atom_sound bounded name)⟩))

theorem FormalUse.signed {file : OriginalFile} {ctx p q n}
    (u : FormalUse file.prefixBytes ctx p q n) (cat r mode)
    (stop : ¬ ∃ a op, (integerOperators file.prefixBytes .multiplying).At q a op) :
    (signedTerms (terms (primary file ctx cat ⟨0,0⟩ r mode)) true).At p (variableAt q) := by
  have kind := u.id
  exact SignedAt.ordinary u.start.2.1 u.start.2.2 (u.start.unsigned (by omega) (by omega))
    ⟨_, FactorAt.primary (u.start.stable.plain (by omega))
      (u.skipped.leaf (Nat.le_succ_of_le u.start.2.2) cat r mode), TailAt.stop stop⟩

end Silver.Dispatch713
