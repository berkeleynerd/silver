module

public import Silver.ProtectedAliNativeStream

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

def pending (p : Parser) (item : Bytes) (a : Bool) : Stream :=
  ⟨p, capture item, a⟩

variable {u : Job} {m : Bool} {p : Parser} {c : Char} {s : Stream} {a : Bool}

theorem permitted_byte (valid : octet c = true) (safe : ascii c = true ∨ s.absolutePath = true) :
    forbidden.run s c = false := by
  change (decide (c.toNat = 0 ∨ 255 < c.toNat) || (decide (127 < c.toNat) && !s.absolutePath)) = false
  obtain ⟨low, high⟩ := of_decide_eq_true valid
  rw [decide_eq_false (show ¬(c.toNat = 0 ∨ 255 < c.toNat) by omega)]
  rcases safe with h | h
  · have within := (of_decide_eq_true h).2
    rw [decide_eq_false (show ¬127 < c.toNat by omega)]
    rfl
  · rw [h]; simp

theorem not_slash (s : Stream) (h : c ≠ '/') : latch.run s c = s := by
  simp only [latch, h, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem space_step (gap : space c = true) :
    byte u m s c = flush.run u m s := by
  simp only [space, Bool.or_eq_true, beq_iff_eq] at gap
  rcases gap with (rfl | rfl) | rfl <;> rw [byte_step, not_slash _ (by decide)] <;> rfl

theorem flush_pending {item : Bytes} {q : Parser} (nonempty : item ≠ [])
    (ok : consume u m p item = some q) :
    flush.run u m (pending p item a) = some (clean q a) := by
  change (if decide ((capture item).data ≠ []) then
    (consume u m p item).map (fun r => {pending p item a with parser := r, item := Why.Native.reset (capture item)}) else some (pending p item a)) = _
  rw [decide_eq_true (captured_nonempty nonempty), ok]
  rfl

theorem data_byte {item : Bytes} (valid : octet c = true) (safe : ascii c = true ∨ a = true)
    (normal : space c = false) (within : lf c = false) :
    ∃ b, byte u m (pending p item a) c = some (pending p (item ++ [c]) b) ∧ (a = true → b = true) := by
  have accepted := permitted_byte (s := pending p item a) valid safe
  rw [byte_step, accepted, normal, within]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, latch]
  split
  · exact ⟨true, by simp only [pending, Why.Native.append_eq, capture_append], fun _ => rfl⟩
  · exact ⟨a, by simp only [pending, Why.Native.append_eq, capture_append], id⟩

theorem data_word {w : Bytes} (valid : ∀ c ∈ w, octet c = true)
    (safe : ∀ c ∈ w, ascii c = true ∨ a = true) (normal : ∀ c ∈ w, space c = false)
    (within : ∀ c ∈ w, lf c = false) (item : Bytes) :
    ∃ b, w.foldlM (byte u m) (pending p item a) = some (pending p (item ++ w) b) ∧
      (a = true → b = true) := by
  induction w generalizing a item with
  | nil => rw [List.append_nil]; exact ⟨a, rfl, id⟩
  | cons c w ih =>
    obtain ⟨b, first, keep⟩ := data_byte (u := u) (m := m) (item := item) (p := p)
      (valid c (.head _)) (safe c (.head _)) (normal c (.head _)) (within c (.head _))
    have safe' (d : Char) (h : d ∈ w) : ascii d = true ∨ b = true :=
      (safe d (.tail _ h)).imp_right keep
    obtain ⟨b', tail, keep'⟩ := ih (fun _ h => valid _ (.tail _ h)) safe'
      (fun _ h => normal _ (.tail _ h)) (fun _ h => within _ (.tail _ h)) (item ++ [c])
    rw [List.append_assoc, List.singleton_append] at tail
    rw [List.foldlM_cons, first]
    exact ⟨b', tail, keep' ∘ keep⟩

private theorem latch_slash (kind : p.kind = .dependency) (field : p.field = 1)
    {opening : Bytes} (start : opening = [] ∨ opening = ['"']) :
    byte u m (pending p opening a) '/' = some (pending p (opening ++ ['/']) true) := by
  have on : latch.run (pending p opening a) '/' = pending p opening true := by
    have atStart : (capture opening).data = [] ∨ (capture opening).data = ['"'.toNat] := by
      rcases start with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    simp only [latch, pending, kind, field, atStart]
    rfl
  rw [byte_step, on]
  change some {pending p opening true with item := Why.Native.append (capture opening) '/'.toNat} = _
  rw [Why.Native.append_eq, capture_append]
  rfl

theorem absolute_word {w : Bytes} (valid : ∀ c ∈ w, octet c = true)
    (normal : ∀ c ∈ w, space c = false) (within : ∀ c ∈ w, lf c = false)
    (kind : p.kind = .dependency) (field : p.field = 1) (start : absolute w = true) :
    w.foldlM (byte u m) (clean p a) = some (pending p w true) := by
  have rest (opening tail : Bytes) (eq : w = opening ++ '/' :: tail)
      (quote : opening = [] ∨ opening = ['"']) :
      w.foldlM (byte u m) (clean p a) = some (pending p w true) := by
    subst w
    have sub : tail ⊆ opening ++ '/' :: tail := fun _ h => List.mem_append_right _ (.tail _ h)
    obtain ⟨b, more, keep⟩ := data_word (u := u) (m := m) (p := p) (a := true)
      (fun c h => valid c (sub h)) (fun _ _ => .inr rfl)
      (fun c h => normal c (sub h)) (fun c h => within c (sub h)) (opening ++ ['/'])
    rw [keep rfl, List.append_assoc, List.singleton_append] at more
    have beginWord : opening.foldlM (byte u m) (clean p a) = some (pending p opening a) := by
      rcases quote with rfl | rfl
      · rfl
      · rw [List.foldlM_cons, byte_step, not_slash _ (by decide)]
        rfl
    rw [List.foldlM_append, beginWord, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons,
      latch_slash kind field quote]
    exact more
  unfold absolute at start
  split at start
  · exact rest [] _ rfl (.inl rfl)
  · exact rest ['"'] _ rfl (.inr rfl)
  · contradiction

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
