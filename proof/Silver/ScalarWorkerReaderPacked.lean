module

public import Silver.ScalarWorkerReaderBounds

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.ScalarReader

open PackageBindings ApplicationPackageNames ApplicationUnits

variable {sources : Bundle}

theorem declarations_in_spec {start info} (valid : sources.Valid)
    (present : declarations (sources.prefix .packageSpecification) start info ≠ []) :
    ∀ name ∈ declarations (sources.prefix .packageSpecification) start info,
      inUnit name (sources.units .packageSpecification) = true := by
  intro name member
  have allowed := (declarations_shape present).names name member
  simp only [Reader.allowed, Bool.and_eq_true] at allowed
  have live := (of_decide_eq_true (Bool.and_eq_true_iff.mp allowed.1.1.1.1).1).2.2.2
  have upper := (declarations_order present).between name member
  rw [sources.prefix_length valid] at upper
  have bounds := sources.span_bounds valid .packageSpecification
  rw [inUnit, valid.2.1]
  exact decide_eq_true ⟨live.1, live.2.1, by omega⟩

private theorem name_extension {text : Source} {n : NameSpan} (rest : Source)
    (size : (text ++ rest).length ≤ maxSourceLength)
    (original : validName (metadataText text) n = true) :
    validName (metadataText (text ++ rest)) n = true ∧
      Named.canonicalName (text ++ rest) n.first n.after = Named.canonicalName text n.first n.after := by
  have span := (of_decide_eq_true (Bool.and_eq_true_iff.mp original).1).2.2.2
  dsimp only [metadataText] at span
  constructor
  · refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨rfl, ?_, size, span.1, span.2.1, ?_⟩, ?_⟩
    · change 0 < (text ++ rest).length
      rw [List.length_append]
      omega
    · change n.after ≤ (text ++ rest).length + 1
      rw [List.length_append]
      omega
    · dsimp only [metadataText, ApplicationUnits.Native.SourceValue.slice]
      rw [List.drop_append_of_le_length (by omega : ((n.first : Int) - 1).toNat ≤ text.length)]
      rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      exact (Bool.and_eq_true_iff.mp original).2
  · unfold Named.canonicalName Named.span Cursor.remaining
    rw [List.drop_append_of_le_length (by omega : n.first - 1 ≤ text.length)]
    rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]

private theorem spelling {text : Source} {a b}
    (left : validName (metadataText text) a = true)
    (right : validName (metadataText text) b = true) :
    sameName (metadataText text) a b = true ↔
    Named.canonicalName text a.first a.after = Named.canonicalName text b.first b.after := by
  have l := (of_decide_eq_true (Bool.and_eq_true_iff.mp left).1).2.2.2
  have r := (of_decide_eq_true (Bool.and_eq_true_iff.mp right).1).2.2.2
  rw [sameName, left, right]
  exact Named.equalName_iff text _ _ _ _ l.1 (Nat.le_of_lt l.2.1) l.2.2 r.1 (Nat.le_of_lt r.2.1) r.2.2

/-- Comparisons on actual spans survive extension from either prefix to
the full pool, for distinct identifiers as well as references to a name. -/
theorem packed_eq {kind : ApplicationUnits.UnitKind} {a b} (valid : sources.Valid)
    (left : validName (metadataText (sources.prefix kind)) a = true)
    (right : validName (metadataText (sources.prefix kind)) b = true) :
    sameName (metadataText (sources.pool.take sources.used)) a b =
      sameName (metadataText (sources.prefix kind)) a b := by
  have shorter : sources.prefix kind <+: sources.pool.take sources.used := by
    have bound := sources.span_bounds valid kind
    apply List.take_prefix_take_left
    omega
  have size : (sources.pool.take sources.used).length ≤ maxSourceLength := by
    rw [List.length_take]
    exact Nat.le_trans (Nat.min_le_left _ _) valid.1.2.1
  obtain ⟨rest, same⟩ := shorter
  rw [← same] at size ⊢
  obtain ⟨la, ea⟩ := name_extension rest size left
  obtain ⟨lb, eb⟩ := name_extension rest size right
  apply Bool.eq_iff_iff.mpr
  rw [spelling la lb, ea, eb, spelling left right]

def Worker.links (info : Metadata) (w : Worker) : List (NameSpan × NameSpan) :=
  [(w.completion,w.declaration), (w.objectName,info.protectedObject),
   (w.operationName,(info.routineAt w.target).specName)] ++
  (if w.target = 2 then
    [(w.scalar.takeActual,w.scalar.request), (w.scalar.assignmentTarget,w.scalar.candidate),
     (w.scalar.functionName,(info.routineAt 4).specName), (w.scalar.functionActual,w.scalar.request),
     (w.scalar.publishObject,info.protectedObject), (w.scalar.publishName,(info.routineAt 3).specName),
     (w.scalar.publishActual,w.scalar.candidate)]
   else []) ++ [(w.closing,w.declaration)]

theorem Bound.links {text info ds w} (h : Bound text info ds w) :
    ∀ p ∈ w.links info, sameName (metadataText text) p.1 p.2 = true := by
  have op := h.operation
  rcases h.role with ⟨first,_⟩ | ⟨second,s⟩
  · rw [first] at op
    simp [Worker.links, first, h.opened, h.closed, h.owner, op]
  · rw [second] at op
    simp [Worker.links, second, h.opened, h.closed, h.owner, op, s.take, s.write, s.compute,
      s.input, s.owner, s.publish, s.output]

theorem Complete.full_bindings {start info ds ws}
    (h : Complete (sources.prefix .packageBody) start info ds ws) (valid : sources.Valid) :
    ∀ w ∈ ws, ∀ p ∈ w.links info,
      sameName (metadataText (sources.pool.take sources.used)) p.1 p.2 = true := by
  intro w member pair site
  have link := (h.bound w member).links pair site
  have names := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp link).1
  exact (packed_eq valid names.1 names.2).trans link

theorem Shape.full_distinct {info ds}
    (h : Shape (sources.prefix .packageSpecification) info ds) (valid : sources.Valid) :
    ds.Pairwise (fun a b => sameName (metadataText (sources.pool.take sources.used)) a b = false) := by
  have live (a) (member : a ∈ ds) :
      validName (metadataText (sources.prefix .packageSpecification)) a = true := by
    have permitted := h.names a member
    simp only [Reader.allowed, Bool.and_eq_true] at permitted
    exact permitted.1.1.1.1
  exact h.distinct.imp_of_mem fun ha hb diff => (packed_eq valid (live _ ha) (live _ hb)).trans diff

theorem Complete.private_pair {start info ds ws}
    (h : Complete (sources.prefix .packageBody) start info ds ws) (valid : sources.Valid) :
    ∀ w ∈ ws, w.target = 2 →
      sameName (metadataText (sources.pool.take sources.used)) w.scalar.request w.scalar.candidate = false := by
  intro w member target
  rcases (h.bound w member).role with ⟨first,_⟩ | ⟨_,sites⟩
  · omega
  · have request := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sites.take).1).2
    have candidate := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sites.write).1).2
    exact (packed_eq valid request candidate).trans sites.distinct

end Silver.Packages.ProtectedObjects.StaticTasks.ScalarReader
