module

public import Silver.ScalarWorkerBoundBody

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission

open PackageBindings ApplicationUnits ApplicationPackageNames StaticTasks
open ScalarFunctions.Initializers.MainPhysical.Application

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Packed

variable {sources : Bundle} {kind : ApplicationUnits.UnitKind}

theorem left {text a b} (h : sameName text a b = true) : validName text a = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem right {text a b} (h : sameName text a b = true) : validName text b = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

theorem same {a b} (valid : sources.Valid)
    (h : sameName (metadataText (sources.prefix kind)) a b = true) :
    sameName (metadataText (sources.pool.take sources.used)) a b = true :=
  (ScalarReader.packed_eq valid (left h) (right h)).trans h

theorem name {n} (valid : sources.Valid)
    (h : validName (metadataText (sources.prefix kind)) n = true) :
    validName (metadataText (sources.pool.take sources.used)) n = true := by
  have ident : sameName (metadataText (sources.prefix kind)) n n = true := by
    simp [sameName, h, Named.equalName]
  exact left (same valid ident)

private theorem spelling {n} (valid : sources.Valid)
    (h : validName (metadataText (sources.prefix kind)) n = true) :
    Named.nameIs (sources.pool.take sources.used) n.first n.after =
      Named.nameIs (sources.prefix kind) n.first n.after := by
  have span := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2.2.2
  have full := (of_decide_eq_true (Bool.and_eq_true_iff.mp (name valid h)).1).2.2.2
  have shorter : sources.prefix kind <+: sources.pool.take sources.used := by
    have bound := sources.span_bounds valid kind
    apply List.take_prefix_take_left
    omega
  have spelling : Named.canonicalName (sources.pool.take sources.used) n.first n.after =
      Named.canonicalName (sources.prefix kind) n.first n.after := by
    obtain ⟨rest, same⟩ := shorter
    dsimp only [metadataText] at span
    unfold Named.canonicalName Named.span Cursor.remaining
    rw [← same, List.drop_append_of_le_length (by omega : n.first - 1 ≤ (sources.prefix kind).length)]
    rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  dsimp only [metadataText] at span full
  funext word
  apply Bool.eq_iff_iff.mpr
  rw [Named.nameIs_iff _ _ _ _ full.1 (Nat.le_of_lt full.2.1) full.2.2,
    Named.nameIs_iff _ _ _ _ span.1 (Nat.le_of_lt span.2.1) span.2.2, spelling]

theorem allowed {n unit obj} (valid : sources.Valid)
    (owner : validName (metadataText (sources.prefix kind)) unit = true)
    (object : validName (metadataText (sources.prefix kind)) obj = true)
    (h : Reader.allowed (sources.prefix kind) n unit obj = true) :
    Reader.allowed (sources.pool.take sources.used) n unit obj = true := by
  have parts := h
  simp only [Reader.allowed, Bool.and_eq_true] at parts
  have named := parts.1.1.1.1
  simp only [Reader.allowed, name valid named, Named.forbiddenName, spelling valid named,
    ScalarReader.packed_eq valid named owner, ScalarReader.packed_eq valid named object]
  simpa only [Reader.allowed, named, Named.forbiddenName] using h

theorem localName {n info ds} (valid : sources.Valid)
    (owner : validName (metadataText (sources.prefix kind)) (ScalarReader.unitName info) = true)
    (object : validName (metadataText (sources.prefix kind)) info.protectedObject = true)
    (helper : validName (metadataText (sources.prefix kind)) (info.routineAt 4).specName = true)
    (named : ∀ d ∈ ds, validName (metadataText (sources.prefix kind)) d = true)
    (h : ScalarReader.privateName (sources.prefix kind) n info ds = true) :
    ScalarReader.privateName (sources.pool.take sources.used) n info ds = true := by
  simp only [ScalarReader.privateName, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h ⊢
  have accepted := h.1.1
  simp only [Reader.allowed, Bool.and_eq_true] at accepted
  have name := accepted.1.1.1.1
  refine ⟨⟨allowed valid owner object h.1.1,
    (ScalarReader.packed_eq valid name helper).trans h.1.2⟩, ?_⟩
  intro d member
  exact (ScalarReader.packed_eq valid name (named d member)).trans (h.2 d member)

end Packed

namespace Inventory

variable {ctx : CurrentTools.Context} {sources : Bundle} (a : Inventory ctx sources)

theorem declarations_in_body_prefix :
    ∀ d ∈ a.original.toStart.names,
      validName (metadataText (sources.prefix .packageBody)) d = true := by
  intro d member
  rw [← (roles a).2.names] at member
  obtain ⟨w, present, rfl⟩ := List.mem_map.mp member
  exact Packed.right ((roles a).2.bound w present).opened

/-- All lexical and scope checks still hold after Main is appended to
the body prefix. The private variables cannot shadow the function, unit,
protected object, task declarations or each other. -/
theorem packed_bound (w : ScalarReader.Worker) (member : w ∈ a.original.workers) :
    ScalarReader.Bound (sources.pool.take sources.used)
      a.original.finalInfo a.original.toStart.names w := by
  have original := (roles a).2.bound w member
  have valid := a.original.valid
  refine ⟨Packed.same valid original.opened, Packed.same valid original.closed,
    Packed.same valid original.owner, Packed.same valid original.operation, original.untimed, ?_⟩
  rcases original.role with feeder | ⟨target,sites⟩
  · exact .inl feeder
  · obtain ⟨_, _, footer⟩ := a.body_footer
    have owner := Packed.right (Bool.and_eq_true_iff.mp footer).1
    have object := Packed.right original.owner
    have helper := Packed.right sites.compute
    exact .inr ⟨target,
      Packed.localName valid owner object helper a.declarations_in_body_prefix sites.request,
      Packed.localName valid owner object helper a.declarations_in_body_prefix sites.candidate,
      (roles a).2.private_pair valid w member target, Packed.same valid sites.take,
      Packed.same valid sites.write, Packed.same valid sites.compute, Packed.same valid sites.input,
      Packed.same valid sites.owner, Packed.same valid sites.publish, Packed.same valid sites.output⟩

theorem sites (w : ScalarReader.Worker) (member : w ∈ a.original.workers) :
    w.names.Pairwise (fun left right => left.after ≤ right.first) ∧
    ∀ n ∈ w.names, validName (metadataText (sources.pool.take sources.used)) n = true ∧
      inUnit n (sources.units .packageBody) = true := by
  obtain ⟨_, order, _⟩ := (roles a).2.order
  refine ⟨(List.pairwise_flatMap.mp order.disjoint).1 w member, ?_⟩
  intro n captured
  exact ⟨(a.packed_bound w member).valid n captured, (a.body_origin w member n captured).1⟩

end Inventory
end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
