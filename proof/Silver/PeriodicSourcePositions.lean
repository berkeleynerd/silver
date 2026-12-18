module

public import Silver.StaticTaskReader
public import Silver.ComposeBounds
public import Silver.ProcedureNameTraceTraversal

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.WorkerSpans
open Reader Native PackageBindings ApplicationPackageNames

set_option maxRecDepth 8192
set_option maxHeartbeats 250000

/-- Propagate a lower bound only on the live continuation. A failed
separator returns zero and cannot restart the next task at byte one. -/
def Advance (p q : Nat) : Prop := q ≠ 0 → p ≠ 0 ∧ p ≤ q

theorem Advance.trans {p q r} (left : Advance p q) (right : Advance q r) :
    Advance p r := by
  intro h
  obtain ⟨hq, qr⟩ := right h
  exact ⟨(left hq).1, Nat.le_trans (left hq).2 qr⟩

theorem skip (text : Source) (p : Nat) : Advance p (Reader.next text p) := by
  intro present
  dsimp only [Reader.next, Compose.skipAt] at present ⊢
  split at present
  · rename_i bounded
    rw [ite_eq_left bounded]
    split at present
    · contradiction
    · rename_i positive
      rw [ite_eq_right positive]
      exact ⟨positive, (Cursor.triviaPosition_bounds text p (Nat.pos_of_ne_zero positive) bounded).1⟩
  · contradiction

theorem identifier_step (text : Source) (p : Nat) :
    Advance p (identifier text p).first ∧ Advance p (identifier text p).after := by
  dsimp only [identifier]
  split
  · exact ⟨fun no => False.elim (no rfl), fun no => False.elim (no rfl)⟩
  · rename_i live
    have entered := Compose.Expressions.model_name_advances text _ live
    exact ⟨skip text p, (skip text p).trans (fun _ =>
      ⟨Nat.ne_of_gt entered.1, Nat.le_of_lt entered.2⟩)⟩

theorem keyword (text : Source) (p : Nat) (s : String) : Advance p (word text p s) := by
  dsimp only [word]
  split
  · exact (identifier_step text p).2
  · exact fun no => False.elim (no rfl)

/- The worker reader sees the prefix ending at the package body.
Valid_Task_Entries reads the full packed source. A keyword followed by
a byte in the prefix has the same token boundary in both views. -/
private theorem comment_extend {text rest : Source} (extra : Source)
    (parsed : Comment text rest) (live : rest ≠ []) :
    Comment (text ++ extra) (rest ++ extra) := by
  induction parsed with
  | eof => contradiction
  | stop c tail line => exact .stop c _ line
  | character c _ _ line _ ih => exact .character c _ _ line (ih live)

private theorem trivia_extend {text rest : Source} (extra : Source)
    (parsed : Trivia text rest) (live : 2 ≤ rest.length) :
    Trivia (text ++ extra) (rest ++ extra) := by
  induction parsed with
  | eof => contradiction
  | stop c tail space plain =>
    cases tail with
    | nil => contradiction
    | cons d tail => exact .stop c _ space plain
  | space c _ _ blank _ ih => exact .space c _ _ blank (ih live)
  | comment _ tail _ comment trivia ih =>
    have nonempty : tail ≠ [] := by
      obtain ⟨span, eq⟩ := trivia_partition trivia
      rw [eq]
      intro empty
      simp at empty
      simp [empty.2] at live
    exact .comment _ _ _ (comment_extend extra comment nonempty) (ih live)

private theorem skip_extend {text : Source} {pos : Nat} (extra : Source)
    (before : pos ≤ text.length + 1) (live : Compose.skipAt text pos < text.length) :
    Compose.skipAt (text ++ extra) pos = Compose.skipAt text pos := by
  by_cases zero : pos = 0
  · simp [Compose.skipAt, zero]
  simp only [Compose.skipAt, zero, ↓reduceIte, Cursor.triviaPosition, Cursor.endPosition] at live ⊢
  have remaining : 2 ≤ (triviaEnd (Cursor.remaining text pos)).length := by omega
  rw [show Cursor.remaining (text ++ extra) pos = Cursor.remaining text pos ++ extra from
    List.drop_append_of_le_length (by omega), trivia_sound (trivia_extend extra
      (trivia_complete (Cursor.remaining text pos)) remaining)]
  simp only [List.length_append]
  omega

private theorem byte_extend {text : Source} {pos : Nat} (extra : Source)
    (inside : 1 ≤ pos ∧ pos ≤ text.length) :
    Cursor.byteAt (text ++ extra) pos = Cursor.byteAt text pos := by
  simp only [Cursor.byteAt, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega : pos - 1 < text.length)]

private theorem tail_extend {text bytes : Source} {pos after : Nat} {previous : Bool} (extra : Source)
    (parsed : Named.IdentifierTail text pos previous bytes after)
    (start : 1 ≤ pos) (live : after ≤ text.length) :
    Named.IdentifierTail (text ++ extra) pos previous bytes after := by
  induction parsed with
  | stop ending =>
    exact .stop (Or.inr (by rw [byte_extend extra ⟨start, live⟩]; exact ending.resolve_left (by omega)))
  | character bound char allowed _ ih =>
    have same := byte_extend extra ⟨start, bound⟩
    rw [← same]
    exact .character (by rw [List.length_append]; omega)
      (by rw [same]; exact char) (by rw [same]; exact allowed)
      (by rw [same]; exact ih (by omega) live)

private theorem identifier_extend {text bytes : Source} {pos after : Nat} (extra : Source)
    (parsed : Named.IdentifierAt text pos bytes after)
    (start : 1 ≤ pos) (live : after ≤ text.length) :
    Named.IdentifierAt (text ++ extra) pos bytes after := by
  cases parsed with
  | identifier bound first rest =>
    have same := byte_extend extra ⟨start, bound⟩
    rw [← same]
    exact .identifier (by rw [List.length_append]; omega) (by rw [same]; exact first)
      (tail_extend extra rest (by omega) live)

/-- The second introducer recognized by Completions is also recognized
by the full application check, with the same original cursor and end. -/
theorem package_word_extend {text : Source} {pos : Nat} {s : String} (extra : Source)
    (live : 1 ≤ word text pos s ∧ word text pos s ≤ text.length) :
    packageWord (text ++ extra) pos s = word text pos s := by
  have positive := keyword _ _ _ (Nat.ne_of_gt live.1)
  have before : pos ≤ text.length + 1 := by omega
  simp only [word, identifier, Reader.next, before, ↓reduceIte] at live ⊢
  by_cases failed : Compose.nameAfter text (Compose.skipAt text pos) = 0
  · simp [failed] at live
  simp only [failed, ↓reduceIte] at live ⊢
  split at live
  · rename_i named
    rw [ite_eq_left named]
    have head := Nat.pos_of_ne_zero named.1
    have advanced := (Compose.Expressions.model_name_advances text _ failed).2
    have endEq : Compose.nameAfter (text ++ extra) (Compose.skipAt text pos) =
        Compose.nameAfter text (Compose.skipAt text pos) := by
      simp only [Compose.nameAfter, named.1, ↓reduceIte] at failed live ⊢
      obtain ⟨bytes, parsed⟩ := Named.identifierEnd_sound _ _ failed
      exact Named.identifierEnd_complete (identifier_extend extra parsed head live.2)
    dsimp only [packageWord]
    rw [skip_extend extra before (Nat.lt_of_lt_of_le advanced live.2), endEq]
    apply ite_eq_left
    refine ⟨named.1, advanced, ?_⟩
    simp only [Named.nameIs, Bool.and_eq_true, decide_eq_true_eq] at named ⊢
    refine ⟨named.2.1, fun i => ?_⟩
    rw [byte_extend extra (by omega)]
    exact named.2.2 i
  · omega

theorem punctuation (text : Source) (p : Nat) (c : Char) : Advance p (mark text p c) := by
  dsimp only [mark]
  split
  · rename_i yes
    exact (skip text p).trans (fun _ => ⟨Nat.ne_of_gt yes.1, Nat.le_succ _⟩)
  · exact fun no => False.elim (no rfl)

private theorem paired (text : Source) (p : Nat) (c : Char) : Advance p (pair text p c) := by
  dsimp only [pair]
  split
  · rename_i yes
    exact (skip text p).trans (fun _ => ⟨Nat.ne_of_gt yes.1, Nat.le_add_right _ _⟩)
  · exact fun no => False.elim (no rfl)

private theorem step (text : Source) (p : Nat) (item : Native.Token) : Advance p (item.take text p) := by
  cases item with
  | keyword s => exact keyword text p s
  | mark c => exact punctuation text p c
  | pair c => exact paired text p c
  | next => exact skip text p
  | realTime =>
    exact ((keyword text p "ada").trans (punctuation text _ '.')).trans (keyword text _ "real_time")

theorem scan_step (text : Source) (p : Nat) (items : List Native.Token) : Advance p (scan text p items) := by
  induction items generalizing p with
  | nil => exact fun live => ⟨live, Nat.le_refl _⟩
  | cons t ts ih => exact (step text p t).trans (ih _)

theorem guard_step (text : Source) (p : Nat) (periodic : Bool) :
    Advance p (if periodic then word text (mark text (word text p "if") ';') "end" else p) := by
  split
  · exact ((keyword text p "if").trans (punctuation text _ ';')).trans (keyword text _ "end")
  · exact fun live => ⟨live, Nat.le_refl _⟩

/-- The value is that of the existing integer grammar on this exact byte
range. The extra restrictions concern only the two constructor arguments. -/
structure DecimalAt (text : Source) (p : Nat) (n : ScalarLiteral.Result) : Prop where
  first : 1 ≤ Reader.next text p
  nonzero : 49 ≤ Cursor.byteAt text (Reader.next text p) ∧ Cursor.byteAt text (Reader.next text p) ≤ 57
  parsed : ScalarLiteral.IntegerAt text (Reader.next text p) n.value n.after
  width : n.after ≤ Reader.next text p + 10
  bounded : 1 ≤ n.value ∧ n.value ≤ 2147483647
  digits : ∀ i ∈ List.range' (Reader.next text p) (n.after - Reader.next text p),
    Guarded.digit (Cursor.byteAt text i)

theorem decimal_at {text : Source} {p : Nat} (live : (decimal text p).after ≠ 0) :
    DecimalAt text p (decimal text p) := by
  dsimp only [decimal] at live ⊢
  split at live
  · exact False.elim (live rfl)
  rename_i first
  rw [ite_eq_right first]
  have start := Decidable.byContradiction first
  split at live
  · exact False.elim (live rfl)
  rename_i ok
  rw [ite_eq_right ok]
  simp only [not_or, Nat.not_lt] at ok
  refine ⟨start.1, start.2.2, ScalarLiteral.read_sound (Nat.le_succ_of_le start.2.1) live,
    ok.2.1, Decidable.byContradiction ok.2.2.1, ?_⟩
  intro i member
  apply Decidable.byContradiction
  exact fun fail => ok.2.2.2 (List.any_eq_true.mpr ⟨i, member, decide_eq_true fail⟩)

theorem decimal_step (text : Source) (p : Nat) : Advance p (decimal text p).after := by
  intro live
  have n := decimal_at live
  have before := skip text p (Nat.ne_of_gt n.first)
  exact ⟨before.1, Nat.le_trans before.2 (Nat.le_of_lt (ScalarLiteral.integer_bounds n.parsed).1)⟩

private theorem fixed_next (text : Source) (pos : Nat) :
    Reader.next text (Reader.next text pos) = Reader.next text pos := by
  unfold Reader.next
  by_cases bound : pos ≤ text.length + 1
  · have after : Compose.skipAt text pos ≤ text.length + 1 := Compose.Expressions.model_skip_valid _ _ bound
    simp only [bound, after, ↓reduceIte, Predicate.skipAt_idempotent]
  · simp [bound, Compose.skipAt]

/-- Once Next has captured a dot or arithmetic operator, the second
trivia skip inside Mark must leave that precise offset unchanged. -/
structure AtSite (text : Source) (p : Nat) (ch : Char) (after : Nat) : Prop where
  first : 1 ≤ p
  found : text[p-1]? = some ch.toNat
  advances : p < after

private theorem site {text : Source} {pos : Nat} {ch : Char} {rest : List Native.Token}
    (fixed : Reader.next text pos = pos) (live : scan text pos (.mark ch :: rest) ≠ 0) :
    AtSite text pos ch (scan text pos (.mark ch :: rest)) := by
  have later := scan_step text (mark text pos ch) rest live
  change AtSite text pos ch (scan text (mark text pos ch) rest)
  dsimp only [mark] at later ⊢
  rw [fixed] at later ⊢
  split at later
  · rename_i matchMark
    rw [ite_eq_left matchMark]
    exact ⟨matchMark.1, matchMark.2.2, later.2⟩
  · exact False.elim (later.1 rfl)

/-- All six inputs before the call, including the parser positions of
both numerals. These equations preserve failure at intermediate cursors. -/
structure Path (text : Source) (p : Nat) (c : Capture) : Prop where
  enter : Advance p c.timing.milliseconds
  ms : c.periodStart ≠ 0 → AtSite text c.timing.milliseconds '.' c.periodStart
  number : c.period = decimal text c.periodStart
  value : c.timing.periodMS = c.period.value
  first : Advance c.period.after c.timing.marginMinus
  minus : c.timing.seconds ≠ 0 → AtSite text c.timing.marginMinus '-' c.timing.seconds
  seconds : c.reserveStart ≠ 0 → AtSite text c.timing.seconds '.' c.reserveStart
  extra : c.reserve = decimal text c.reserveStart
  third : Advance c.reserve.after c.timing.periodMinus
  subtract : c.timing.addition ≠ 0 → AtSite text c.timing.periodMinus '-' c.timing.addition
  plus : c.after ≠ 0 → AtSite text c.timing.addition '+' c.after

private theorem adjacent (text : Source) (start : Nat) (before after : List Native.Token) (ch : Char)
    (ending : before.getLast? = some .next) (opening : after.head? = some (.mark ch)) :
    let pos := scan text start before
    scan text pos after ≠ 0 → AtSite text pos ch (scan text pos after) := by
  obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp ending
  obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.mp opening
  refine site ?_
  simp only [scan, List.foldl_append, List.foldl_cons, List.foldl_nil, Native.Token.take, fixed_next]

-- Reuse the proved scan equations without normalizing the whole prefix
-- each time Lean compares two intermediate source offsets.
attribute [local irreducible] Native.scan Reader.decimal

private theorem at_capture (text : Source) (p : Nat) : Path text p (capture plan text p) := by
  let interval := plan.interval ++ plan.periodArgument
  let threshold := plan.threshold.flatten ++ plan.marginMinus
  let reserve := plan.reserve ++ plan.reserveArgument
  let increment := plan.subtraction.flatten ++ plan.addition
  let wait := plan.update.flatten ++ plan.waitEnd
  let ms := scan text p (plan.period.flatten ++ plan.milliseconds)
  let period := decimal text (scan text ms interval)
  let minus := scan text period.after threshold
  let seconds := scan text minus plan.seconds
  let extra := decimal text (scan text seconds reserve)
  let sub := scan text extra.after plan.periodMinus
  dsimp only [capture]
  exact ⟨scan_step text p (plan.period.flatten ++ plan.milliseconds),
    adjacent text p (plan.period.flatten ++ plan.milliseconds) interval '.' rfl rfl,
    rfl, rfl, scan_step text period.after threshold,
    adjacent text period.after threshold plan.seconds '-' rfl rfl,
    adjacent text minus plan.seconds reserve '.' rfl rfl,
    rfl, scan_step text extra.after plan.periodMinus,
    adjacent text extra.after plan.periodMinus increment '-' rfl rfl,
    adjacent text sub increment wait '+' rfl rfl⟩

structure Sites (text : Source) (p : Nat) (c : Capture) : Prop where
  entered : p ≠ 0 ∧ p ≤ c.timing.milliseconds
  ms : AtSite text c.timing.milliseconds '.' c.periodStart
  value : c.timing.periodMS = c.period.value
  period : DecimalAt text c.periodStart c.period
  threshold : c.periodStart ≤ c.period.after ∧ c.period.after ≤ c.timing.marginMinus
  minus : AtSite text c.timing.marginMinus '-' c.timing.seconds
  seconds : AtSite text c.timing.seconds '.' c.reserveStart
  margin : DecimalAt text c.reserveStart c.reserve
  guard : c.reserveStart ≤ c.reserve.after ∧ c.reserve.after ≤ c.timing.periodMinus
  subtract : AtSite text c.timing.periodMinus '-' c.timing.addition
  plus : AtSite text c.timing.addition '+' c.after

theorem Path.sites {text p c} (path : Path text p c) (live : c.after ≠ 0) : Sites text p c := by
  have plus := path.plus live
  have sub := path.subtract (Nat.ne_of_gt plus.first)
  have third := path.third (Nat.ne_of_gt sub.first)
  have margin := third.1
  rw [path.extra] at margin
  have second := decimal_step _ _ margin
  have seconds := path.seconds second.1
  have minus := path.minus (Nat.ne_of_gt seconds.first)
  have first := path.first (Nat.ne_of_gt minus.first)
  have period := first.1
  rw [path.number] at period
  have initial := decimal_step _ _ period
  have ms := path.ms initial.1
  refine ⟨path.enter (Nat.ne_of_gt ms.first), ms, path.value, ?_, ?_, minus, seconds, ?_, ?_, sub, plus⟩
  · rw [path.number]; exact decimal_at period
  · exact ⟨by rw [path.number]; exact initial.2, first.2⟩
  · rw [path.extra]; exact decimal_at margin
  · exact ⟨by rw [path.extra]; exact second.2, third.2⟩

attribute [local irreducible] Reader.capture

private theorem accepted {text p c} (path : Path text p c) (head : Head)
    (result : head = if c.reserve.value ≠ plan.margin then {} else ⟨c.after, c.timing⟩)
    (live : head.after ≠ 0) :
    Sites text p c ∧ c.reserve.value = 15811200 ∧ head = ⟨c.after, c.timing⟩ := by
  split at result
  · rw [result] at live
    exact False.elim (live rfl)
  · rename_i ok
    rw [result] at live
    exact ⟨path.sites live, Decidable.byContradiction ok, result⟩

theorem captured {text p} (live : (readPrefix text p true).after ≠ 0) :
    let c := capture plan text (word text p "is")
    Sites text (word text p "is") c ∧ c.reserve.value = 15811200 ∧
    readPrefix text p true = ⟨c.after, c.timing⟩ :=
  accepted (at_capture text (word text p "is")) (readPrefix text p true)
    (by simp only [readPrefix, Bool.not_true, Bool.false_eq_true, ↓reduceIte]) live

theorem checked_fields {text info decl name obj op closing periodic timed timing p w q}
    (ok : checkBody text info decl name obj op closing periodic timed timing p = some (w,q)) :
    w.completion = name ∧ w.objectName = obj ∧ w.operationName = op ∧ w.closing = closing ∧
    w.timing = timing ∧ q = p := by
  unfold checkBody at ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem source_head {periodic text p info d w q}
    (parsed : readBody periodic text p info d = some (w,q)) :
    let head := readPrefix text w.completion.after (periodic && w.target == 1)
    head.after ≠ 0 ∧ w.timing = head.timing ∧ w.objectName = identifier text head.after ∧
      head.after ≤ w.objectName.first := by
  have role := readBody_role parsed
  have owner := (readBody_sound parsed).1.2.2.2.2.2
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp owner).1).1
  have live := (of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1).2.2.2.1
  unfold readBody at parsed
  obtain ⟨opened, obj, _, _, timing, _⟩ := checked_fields parsed
  dsimp only
  rw [← role, opened, obj, timing]
  rw [obj] at live
  have step := (identifier_step text _).1 (Nat.ne_of_gt live)
  exact ⟨step.1, rfl, rfl, step.2⟩

theorem Sites.ordered {text p c} (sites : Sites text p c) : p ≤ c.after := by
  have start := sites.entered.2
  have a := sites.ms.advances
  have b := sites.threshold
  have c := sites.minus.advances
  have d := sites.seconds.advances
  have e := sites.guard
  have f := sites.subtract.advances
  have g := sites.plus.advances
  omega

theorem prefix_step (text : Source) (p : Nat) (periodic : Bool) :
    Advance p (readPrefix text p periodic).after := by
  cases periodic with
  | false =>
    simp only [readPrefix, Bool.not_false, ↓reduceIte]
    exact (keyword text p "is").trans (scan_step text _ plan.ordinary)
  | true =>
    intro live
    obtain ⟨sites, _, parsed⟩ := captured live
    rw [parsed]
    have before := keyword text p "is" sites.entered.1
    exact ⟨before.1, Nat.le_trans before.2 sites.ordered⟩

end Silver.Packages.ProtectedObjects.StaticTasks.WorkerSpans
