module

public import Silver.ApplicationUnits
public import Silver.SourceDeclarations
public import Silver.GuardedExamples

@[expose] public section

namespace Silver.FiniteWitness

theorem trivia_padding (n : Nat) (source : Source) :
    triviaEnd (List.replicate n 32 ++ source) = triviaEnd source := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, triviaEnd]
    simp only [whitespace, BEq.rfl, Bool.true_or, ↓reduceIte, ih]

theorem suffix_padding (n : Nat) (source : Source) (tokens : List Token) :
    suffixMatches tokens (List.replicate n 32 ++ source) = suffixMatches tokens source := by
  cases tokens <;> simp only [suffixMatches, trivia_padding]

theorem padding_preserves (n : Nat) {source : Source} (accepted : accepts source = true) :
    Member (List.replicate n 32 ++ source) := by
  apply accepts_sound
  rw [accepts, suffix_padding, List.all_append]
  have positive := (accepts_sound _ accepted).1
  have larger : 0 < (List.replicate n 32 ++ source).length := by
    rw [List.length_append]
    omega
  have permitted : (List.replicate n 32).all allowedCharacter = true := by
    rw [List.all_eq_true]
    intro byte present
    have same := (List.mem_replicate.mp present).2
    subst byte
    decide
  rw [accepts] at accepted
  simpa only [larger, positive, decide_true, permitted, Bool.true_and] using accepted

def small : Source :=
  "procedure Main is pragma SPARK_Mode (On); begin null; end Main;".toList.map Char.toNat

theorem unbounded (n : Nat) :
    ∃ source : Source, n < source.length ∧ Cursor.isMember source = true ∧
      Semantics.automaticDischarge source = some true := by
  have member := padding_preserves n (source := small) (by decide +kernel)
  refine ⟨_, ?_, (Cursor.isMember_iff _).mpr member, Semantics.automatic_discharge_complete member⟩
  rw [List.length_append, List.length_replicate]
  have positive : 0 < small.length := by decide +kernel
  omega

open Guarded in
theorem guard_iff {source : Source} {program : Guarded.Program}
    (positive : 0 < source.length) (charset : ∀ b ∈ source, allowedCharacter b = true)
    (parsed : Guarded.Parsed source Guarded.requiredTokens 1 1 {} 0 0 program.events) :
    Guarded.Member source ↔ program.defaultValue.length ≤ program.capacity := by
  have total := Guarded.parsed_capacity parsed
  have same := Guarded.payloadBytes_eq parsed
  simp only [Guarded.Program.events, Guarded.finalCapacity, Nat.zero_add] at total
  simp only [Guarded.Program.events, Guarded.literalBytes] at same
  constructor
  · intro member
    have limited := member.2.1
    omega
  · intro limited
    exact ⟨positive, by omega, charset, _, parsed⟩

theorem guarded_extension {source : Source} (positive : 0 < source.length)
    (prior : source.length ≤ 4096) (charset : ∀ b ∈ source, allowedCharacter b = true)
    (parse : ∃ events, Guarded.Parsed source Guarded.requiredTokens 1 1 {} 0 0 events) :
    Guarded.accepts source = true := by
  obtain ⟨events, parsed⟩ := parse
  apply (Guarded.accepts_iff_member _).mpr
  refine ⟨positive, ?_, charset, events, parsed⟩
  rw [Guarded.payloadBytes_eq parsed]
  have consumed := Guarded.parsed_literal_consumption parsed (by omega) (by omega)
  unfold valueLimit
  omega

theorem guarded_discharge {source : Source} (accepted : Guarded.accepts source = true) :
    ∃ program, Guarded.SourceMeaning source program ∧
      Semantics.discharge (Guarded.obligations program) = true := by
  obtain ⟨program, meaning⟩ := Guarded.member_has_meaning ((Guarded.accepts_iff_member _).mp accepted)
  exact ⟨program, meaning, Guarded.all_obligations_discharge meaning⟩

#print axioms unbounded
#print axioms guard_iff
#print axioms guarded_extension
#print axioms guarded_discharge
#print axioms Semantics.admitted_assurance
#print axioms ApplicationUnits.pack_valid
#print axioms ApplicationUnits.pack_originals
#print axioms Guarded.selected_range_bounds
#print axioms Guarded.missing_uses_default
#print axioms Source.reconstructed_source_lex

end Silver.FiniteWitness
