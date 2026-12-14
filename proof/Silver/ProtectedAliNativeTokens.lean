module

public import Silver.ProtectedAliNativeRaw

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

open Tag (word)
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- Suffix invariant during the physical read. Before a high byte, either
we have already crossed the slash, or a header D and its absolute filename
are at the front of the remaining words. The branch accepting ordinary
rows does not constrain the number, length, or spelling of ignored words. -/
inductive Safe : Parser → Bool → Line → Prop
  | ordinary {p b ws} : (∀ w ∈ ws, w.all ascii = true) → Safe p b ws
  | latched {p ws} : Safe p true ws
  | atFile {p b w ws} : p.kind = .dependency → p.field = 1 → absolute w = true → Safe p b (w :: ws)
  | atTag {d : Data} {b w ws} : d.phase = .header → absolute w = true →
      Safe (boundary d) b (word .dependency :: w :: ws)

variable {u : Job} {m : Bool} {p q : Parser} {a : Bool} {ws : Line} {cs : Bytes}

theorem valid_start {d : Data} (ok : line u m d ws = some q) (allowed : supportedBytes ws = true) :
    Safe (boundary d) false ws := by
  rcases Bool.or_eq_true_iff.mp allowed with ordinary | path
  · exact .ordinary (List.all_eq_true.mp ordinary)
  · split at path
    · rename_i file rest
      have phase : d.phase = .header := by
        apply Classical.byContradiction
        intro other
        have bad : consume u m (boundary d) (word .dependency) = none := by
          cases d with
          | mk phase _ _ _ _ _ _ _ =>
            cases phase with
            | header => exact (other rfl).elim
            | graph | finished => rfl
        change line u m d (word .dependency :: file :: rest) = _ at ok
        simp only [line, List.foldlM_cons, bad, Option.bind_eq_bind, Option.bind_none] at ok
        contradiction
      exact .atTag phase path
    · contradiction

theorem token {w : Bytes} (valid : ∀ c ∈ w, octet c = true) (normal : ∀ c ∈ w, space c = false)
    (within : ∀ c ∈ w, lf c = false) (nonempty : w ≠ []) (safe : Safe p a (w :: ws))
    (ok : consume u m p w = some q) :
    ∃ b, (w.foldlM (byte u m) (clean p a)).bind (flush.run u m) = some (clean q b) ∧ Safe q b ws := by
  have project (b : Bool) (run : w.foldlM (byte u m) (clean p a) = some (pending p w b))
      (next : Safe q b ws) :
      (w.foldlM (byte u m) (clean p a)).bind (flush.run u m) = some (clean q b) ∧ Safe q b ws := by
    rw [run, Option.bind_some, flush_pending nonempty ok]
    exact ⟨rfl, next⟩
  have basic (allowed : ∀ c ∈ w, ascii c = true ∨ a = true) :=
    data_word (u := u) (m := m) (p := p) valid allowed normal within []
  cases safe with
  | ordinary asciiRow =>
    obtain ⟨b, run, _⟩ := basic (fun _ h => .inl (List.all_eq_true.mp (asciiRow _ (.head _)) _ h))
    exact ⟨b, project b run (.ordinary (fun _ h => asciiRow _ (.tail _ h)))⟩
  | latched =>
    obtain ⟨b, run, keep⟩ := basic (fun _ _ => .inr rfl)
    rw [keep rfl] at run
    exact ⟨true, project true run .latched⟩
  | atFile kind field start =>
    exact ⟨true, project true (absolute_word valid normal within kind field start) .latched⟩
  | atTag phase start =>
    have dAscii : (word .dependency).all ascii = true := by decide
    obtain ⟨b, run, _⟩ := basic (fun _ h => .inl (List.all_eq_true.mp dAscii _ h))
    rw [dep_start phase, Option.some.injEq] at ok
    subst q
    exact ⟨b, project b run (.atFile rfl rfl start)⟩

theorem fields (layout : Separated space cs ws)
    (valid : ∀ c ∈ cs, octet c = true) (within : ∀ c ∈ cs, lf c = false)
    (safe : Safe p a ws) (ok : ws.foldlM (consume u m) p = some q) :
    ∃ b, (cs.foldlM (byte u m) (clean p a)).bind (flush.run u m) = some (clean q b) := by
  induction layout generalizing p a with
  | empty =>
    change some p = some q at ok
    cases ok
    exact ⟨a, rfl⟩
  | skip gap _ ih =>
    rw [List.foldlM_cons, space_step gap]
    exact ih (fun _ h => valid _ (.tail _ h)) (fun _ h => within _ (.tail _ h)) safe ok
  | @last w nonempty normal =>
    have one : consume u m p w = some q := by
      rw [List.foldlM_cons] at ok
      simpa only [List.foldlM_nil, bind_pure] using ok
    obtain ⟨b, run, _⟩ := token valid normal within nonempty safe one
    exact ⟨b, run⟩
  | @next w c cs ws nonempty normal gap _ ih =>
    rw [List.foldlM_cons] at ok
    cases step : consume u m p w with
    | none => rw [step] at ok; contradiction
    | some r =>
      rw [step, Option.bind_eq_bind, Option.bind_some] at ok
      obtain ⟨b, run, next⟩ := token (fun _ h => valid _ (List.mem_append_left _ h)) normal
        (fun _ h => within _ (List.mem_append_left _ h)) nonempty safe step
      have sub : cs ⊆ w ++ c :: cs := fun _ h => List.mem_append_right _ (.tail _ h)
      obtain ⟨b', tail⟩ := ih (fun _ h => valid _ (sub h)) (fun _ h => within _ (sub h)) next ok
      rw [List.foldlM_append]
      simp only [List.foldlM_cons, space_step gap, Option.bind_eq_bind]
      cases value : w.foldlM (byte u m) (clean p a) with
      | none => rw [value] at run; contradiction
      | some t =>
        rw [value, Option.bind_some] at run
        simp only [Option.bind_some, run]
        exact ⟨b', tail⟩

theorem physical_line {d e : Data} (layout : Separated space cs ws)
    (valid : ∀ c ∈ cs, octet c = true) (within : ∀ c ∈ cs, lf c = false)
    (safe : supportedBytes ws = true) (ok : line u m d ws = some (boundary e)) :
    (cs.foldlM (byte u m) (clean (boundary d))).bind (finish u m) = some (clean (boundary e)) := by
  have initial := valid_start ok safe
  unfold line at ok
  cases parsed : ws.foldlM (consume u m) (boundary d) with
  | none => rw [parsed] at ok; contradiction
  | some q =>
    rw [parsed, Option.bind_some] at ok
    obtain ⟨b, run⟩ := fields layout valid within initial parsed
    cases state : cs.foldlM (byte u m) (clean (boundary d)) with
    | none => rw [state] at run; contradiction
    | some t =>
      rw [state, Option.bind_some] at run
      rw [Option.bind_some, finish, run, Option.bind_some]
      change (endLine.run q).map (fun p => clean p) = _
      rw [ok]
      rfl

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
