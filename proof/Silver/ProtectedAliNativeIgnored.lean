module

public import Silver.ProtectedAliNativeLine

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

open Tag (word)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def atField (d : Data) (k : Kind) (n : Nat) : Parser := {data := d, kind := k, field := n}

variable {u : Job} {m : Bool} {d : Data}

theorem header_start (h : d.phase = .header) (w : Bytes) :
    consume u m (boundary d) w =
      if matchBytes (capture w) (word .unitRow) then some (atField d .unitRow 1)
      else if matchBytes (capture w) (word .dependency) then some (atField d .dependency 1)
      else if matchBytes (capture w) (word .version) then some (atField d .version 1)
      else if matchBytes (capture w) (word .graph) then none else some (atField d .other 1) := by
  rw [consume_eq]
  simp only [first, shortIf, shortElsif, shortElse, elsif, Fragment.wrap, arm, boundary, h,
    ↓reduceIte, show increment 0 = 1 by rfl]
  rfl

theorem graph_start (h : d.phase = .graph) :
    consume u m (boundary d) (word .graph) = some (atField d .gg 1) := by
  rw [consume_eq]
  simp only [first, shortIf, elsif, Fragment.wrap, arm, boundary, h,
    ↓reduceIte, show increment 0 = 1 by rfl, decide_true]
  rfl

theorem graph_tag (u m d w) :
    consume u m (atField d .gg 1) w =
      if matchBytes (capture w) (word .direct) then some (atField d .direct 2)
      else if matchBytes (capture w) (word .locking) then some (atField d .locking 2)
      else if matchBytes (capture w) (word .singleton) then some (atField d .instance 2)
      else if matchBytes (capture w) (word .finish) then some (atField d .marker 2)
      else some (atField d .other 2) := by rfl

theorem dep_start (h : d.phase = .header) :
    consume u m (boundary d) (word .dependency) = some (atField d .dependency 1) := by
  rw [header_start h]
  rfl

private theorem step_idle {n : Nat} {k : Kind} (positive : 1 ≤ n)
    (quiet : k = .other ∨ (k = .dependency ∧ 2 ≤ n) ∨ (k = .unitRow ∧ 3 ≤ n)) (w) :
    consume u m (atField d k n) w = some (atField d k (increment n)) := by
  have higher (i : Nat) (bounded : i ≤ 3) (le : i ≤ n) : i < increment n := by
    have cap : 3 < unknown + 8 := by decide
    unfold increment
    split <;> omega
  have h1 := Nat.ne_of_gt (higher 1 (by decide) positive)
  rw [consume_eq]
  simp only [atField, h1, ↓reduceIte]
  rcases quiet with rfl | ⟨rfl, ge⟩ | ⟨rfl, ge⟩
  · rfl
  · have h2 := Nat.ne_of_gt (higher 2 (by decide) ge)
    simp only [caseKind, dependency, shortIf, elsif, arm, Fragment.wrap, fieldIs, decide_eq_true_eq,
      h2, Bool.false_eq_true, ↓reduceIte]
    rfl
  · have h2 := Nat.ne_of_gt (higher 2 (by decide) (by omega))
    have h3 := Nat.ne_of_gt (higher 3 (by decide) ge)
    simp only [caseKind, unitRow, branch, elsif, arm, Fragment.wrap, fieldIs, decide_eq_true_eq,
      h2, h3, ↓reduceIte]
    rfl

theorem idle {n : Nat} {k : Kind} {rest : Line} (positive : 1 ≤ n)
    (quiet : k = .other ∨ (k = .dependency ∧ 2 ≤ n) ∨
      (k = .unitRow ∧ 3 ≤ n ∧ (4 ≤ n ∨ rest ≠ []))) :
    (rest.foldlM (consume u m) (atField d k n)).bind endLine.run = some (boundary d) := by
  induction rest generalizing n with
  | nil =>
    have nonzero : n ≠ 0 := by omega
    rcases quiet with rfl | ⟨rfl, _⟩ | ⟨rfl, _, more⟩
    · simp only [List.foldlM_nil, Option.pure_def, Option.bind_some, endLine_eq, atField, nonzero, ↓reduceIte]
      rfl
    · simp only [List.foldlM_nil, Option.pure_def, Option.bind_some, endLine_eq, atField, nonzero, ↓reduceIte]
      rfl
    · have ge : 4 ≤ n := more.resolve_right (by simp)
      simp only [List.foldlM_nil, Option.pure_def, Option.bind_some, endLine_eq, atField, nonzero, ↓reduceIte,
        checkLine, ge, decide_true]
      rfl
  | cons w rest ih =>
    have lower := increment_mono n
    have after : 3 ≤ n → 4 ≤ increment n := by
      have cap : 4 ≤ unknown + 8 := by decide
      unfold increment
      split <;> omega
    have run := step_idle (u := u) (m := m) (d := d) (k := k) positive
      (by grind only) w
    rw [List.foldlM_cons, run]
    simp only [Option.bind_eq_bind, Option.bind_some]
    apply ih (by omega)
    rcases quiet with h | ⟨h, ge⟩ | ⟨h, ge, _⟩
    · exact .inl h
    · exact .inr (.inl ⟨h, by omega⟩)
    · exact .inr (.inr ⟨h, by omega, .inl (after ge)⟩)

theorem note_header (h : d.phase = .header) (row) (note : HeaderNote u row) :
    line u m d row = some (boundary d) := by
  cases note with
  | blank => rfl
  | @dependency file rest different =>
    have step : consume u m (atField d .dependency 1) file =
        some {atField d .dependency 2 with selected := matchBytes (capture file) (stem u ++ word .ads)} := by rfl
    rw [miss different] at step
    simp only [line, List.foldlM_cons, dep_start h, Option.bind_eq_bind, Option.bind_some, step]
    exact idle (k := .dependency) (n := 2) (by decide) (.inr (.inl ⟨rfl, by decide⟩))
  | «opaque» other =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    simp only [line, List.foldlM_cons, header_start h, miss other.1, miss other.2.1,
      miss other.2.2.1, miss other.2.2.2, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_some]
    exact idle (by decide) (.inl rfl)

theorem note_graph (h : d.phase = .graph) (row) (note : GraphNote row) :
    line u m d row = some (boundary d) := by
  cases note with
  | blank => rfl
  | «opaque» other =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    simp only [line, List.foldlM_cons, graph_start h, graph_tag, miss other.1, miss other.2.1,
      miss other.2.2.1, miss other.2.2.2, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_some]
    exact idle (by decide) (.inl rfl)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
