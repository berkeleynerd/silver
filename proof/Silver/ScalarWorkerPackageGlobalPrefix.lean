module

public import Silver.ScalarWorkerPackageGlobalTables

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls
open Compose

/-- Text in the body extends the original packed specification. Every byte
of an already-validated declaration span is identical on both prefixes. -/
private theorem canonical_append (text rest : Source) {first after : Nat}
    (positive : 0 < first) (ordered : first < after) (bounded : after ≤ text.length + 1) :
    Named.canonicalName (text ++ rest) first after = Named.canonicalName text first after := by
  unfold Named.canonicalName Named.span Cursor.remaining
  rw [List.drop_append_of_le_length (by omega : first - 1 ≤ text.length)]
  rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]

private theorem forbidden_append (text rest : Source) {first after : Nat}
    (positive : 0 < first) (ordered : first < after) (bounded : after ≤ text.length + 1) :
    Named.forbiddenName (text ++ rest) first after = Named.forbiddenName text first after := by
  apply Bool.eq_iff_iff.mpr
  rw [Named.forbiddenName_iff _ _ _ positive (Nat.le_of_lt ordered) (by simp only [List.length_append]; omega),
    Named.forbiddenName_iff _ _ _ positive (Nat.le_of_lt ordered) bounded, canonical_append text rest positive ordered bounded]

/-- Preserve both tables' spelling rules and cross-table separation at the
Package_Body_At input; all original spans are bounded by the shorter text. -/
theorem GlobalNames.extend {short long : Source} {s : ParserState} (prior : GlobalNames short s.scalarNames s.booleanNames)
    (framed : ApplicationPackageDeclarations.ReaderFrame short s) (prefixOf : short <+: long) :
    GlobalNames long s.scalarNames s.booleanNames := by
  obtain ⟨rest, rfl⟩ := prefixOf
  have scalars := framed.native.base.2.2.2.2.2.1
  have flags := framed.native.base.booleans
  constructor
  · intro row member
    have span := scalars.2 row member
    exact ⟨(prior.scalar row member).1, (forbidden_append short rest span.1 span.2.1 span.2.2.1).trans
      (prior.scalar row member).2⟩
  · intro row member
    have span := flags.2 row member
    exact ⟨(prior.boolean row member).1, (forbidden_append short rest span.1 span.2.1 span.2.2.1).trans
      (prior.boolean row member).2⟩
  · intro row member flag chosen
    have left := scalars.2 row member
    have right := flags.2 flag chosen
    apply Bool.eq_false_iff.mpr
    intro same
    have longer {after : Nat} (bound : after ≤ short.length + 1) : after ≤ (short ++ rest).length + 1 := by
      simp only [List.length_append]; omega
    have spelled := (Named.equalName_iff _ _ _ _ _ left.1 (Nat.le_of_lt left.2.1) (longer left.2.2.1)
      right.1 (Nat.le_of_lt right.2.1) (longer right.2.2.1)).mp same
    rw [canonical_append short rest left.1 left.2.1 left.2.2.1,
      canonical_append short rest right.1 right.2.1 right.2.2.1] at spelled
    have old := (Named.equalName_iff _ _ _ _ _ left.1 (Nat.le_of_lt left.2.1) left.2.2.1
      right.1 (Nat.le_of_lt right.2.1) right.2.2.1).mpr spelled
    rw [prior.apart row member flag chosen] at old
    contradiction

theorem specification_body_prefix {sources : ApplicationUnits.Bundle} (valid : sources.Valid) :
    sources.prefix .packageSpecification <+: sources.prefix .packageBody := by
  have follows := valid.2.2.2.1
  have body := (sources.span_bounds valid .packageBody).2.1
  apply List.take_prefix_take_left
  omega

end Silver.ScalarFunctions.Initializers.PackageNoCalls
