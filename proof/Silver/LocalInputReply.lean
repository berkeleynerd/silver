module

public import Silver.LocalInputReader

@[expose] public section

namespace Silver.LocalInput

def Buffer (bytes : Source) : Prop :=
  bytes.length = width ∧ ∀ b ∈ bytes, Output.printable b = true

structure ReadResult.Valid (r : ReadResult) : Prop where
  buffer : Buffer r.line
  count : r.count ≤ width
  status : r.status ≤ 6
  failureClears : r.status ≠ 0 → r.line = blank ∧ r.count = 0
  padding : r.line.drop r.count = List.replicate (width - r.count) 32

theorem blank_buffer : Buffer blank := by
  constructor
  · exact List.length_replicate
  · intro b member
    have same := (List.mem_replicate.mp member).2
    subst b
    decide

theorem pad_buffer {bytes : Source} (size : bytes.length ≤ width)
    (ok : ∀ b ∈ bytes, Output.printable b = true) : Buffer (pad bytes) := by
  constructor
  · simp only [pad, List.length_append, List.length_replicate]
    omega
  · intro b member
    rcases List.mem_append.mp member with payload | spaces
    · exact ok b payload
    · exact blank_buffer.2 b (List.mem_replicate.mpr ⟨by decide, (List.mem_replicate.mp spaces).2⟩)

theorem Segment.bounded (s : Segment) : s.code ≤ 6 := by
  cases h : s.boundary <;> simp only [code, h]
  · split
    · decide
    · split <;> decide
  · split
    · decide
    · split <;> decide
  · decide
  · decide

theorem finish_valid (pos : Nat) (s : Segment) : (finish pos s).Valid := by
  unfold finish
  split
  · rename_i ok
    have facts := (Segment.success _).mp ok
    refine ⟨pad_buffer facts.2.1 facts.2.2, facts.2.1, Nat.zero_le _, fun no => False.elim (no rfl), ?_⟩
    exact List.drop_left
  · exact ⟨blank_buffer, Nat.zero_le _, s.bounded, fun _ => ⟨rfl, rfl⟩, rfl⟩

variable {input : Input} {reader : Reader} {r : ReadResult}

theorem ReadAt.valid (site : ReadAt input reader r) : r.Valid := by
  cases site with
  | terminal =>
    refine ⟨blank_buffer, Nat.zero_le _, ?_, fun _ => ⟨rfl, rfl⟩, rfl⟩
    change reader.mode.latched ≤ 6
    cases reader.mode <;> decide
  | ready => exact finish_valid _ _

theorem ReadAt.consumption (site : ReadAt input reader r) :
    reader.position ≤ r.next.position ∧ r.next.position ≤ reader.position + attempts ∧
    (reader.mode = .ready → reader.position < r.next.position) ∧
    (reader.mode ≠ .ready → r.next = reader) := by
  cases site with
  | terminal latched =>
    exact ⟨Nat.le_refl _, Nat.le_add_right _ _, fun e => False.elim (latched e), fun _ => rfl⟩
  | ready ready observed =>
    rw [finish_next]
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left observed.budget.1 _,
      fun _ => Nat.lt_add_of_pos_right (observed.budget.2.1 (by decide)), fun h => False.elim (h ready)⟩

theorem ReadAt.success (site : ReadAt input reader r) (ok : r.status = 0) :
    reader.mode = .ready ∧ ∃ bytes,
      Observed input reader.position attempts ⟨bytes, .lf⟩ ∧
      bytes.length ≤ width ∧ (∀ b ∈ bytes, Output.printable b = true) ∧
      r.line = pad bytes ∧ r.count = bytes.length ∧ r.next = ⟨.ready, reader.position + (bytes.length + 1)⟩ := by
  cases site with
  | terminal latched =>
    change reader.mode.latched = 0 at ok
    cases h : reader.mode <;> simp [Mode.latched, h] at ok latched
  | @ready seg ready observed =>
    rw [finish_status] at ok
    have facts := seg.success.mp ok
    cases seg with
    | mk bytes boundary =>
      have equal : boundary = .lf := facts.1
      subst boundary
      refine ⟨ready, bytes, observed, facts.2.1, facts.2.2, ?_⟩
      rw [finish, ite_eq_left ok]
      exact ⟨rfl, rfl, rfl⟩

/-- Even rejected records permit a new attempt only at a known boundary. -/
theorem ReadAt.resumed (site : ReadAt input reader r) (ready : r.next.mode = .ready) :
    reader.mode = .ready ∧ ∃ bytes,
      Observed input reader.position attempts ⟨bytes, .lf⟩ ∧
      r.next.position = reader.position + (bytes.length + 1) ∧
      input (r.next.position - 1) = .byte 10 := by
  cases site with
  | terminal latched => exact False.elim (latched ready)
  | @ready seg openStream observed =>
    rw [finish_next] at ready ⊢
    cases seg with
    | mk bytes boundary =>
      cases boundary <;> try contradiction
      refine ⟨openStream, bytes, observed, rfl, ?_⟩
      change input (reader.position + (bytes.length + 1) - 1) = .byte 10
      rw [← Nat.add_assoc, Nat.add_sub_cancel]
      exact observed.stop

/-- End of stream during excess data can report "too long" once. All later
reads report EOF, with no new descriptor access, even if more bytes appear. -/
theorem retry_after_boundary {pos : Nat} {s : Segment} (terminal : s.boundary ≠ .lf)
    (later : Input) :
    let next := (finish pos s).next
    readLine later next = ⟨blank, 0, s.boundary.mode.latched, next⟩ := by
  rw [finish_next]
  exact read_latched _ _ (by cases h : s.boundary <;> simp_all [Boundary.mode])

end Silver.LocalInput
