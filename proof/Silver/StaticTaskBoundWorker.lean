module

public import Silver.StaticTaskTraversal
public import Silver.ProcedureNameIdentity

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks
open PackageBindings ApplicationPackageNames ApplicationUnits Reader
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers MainPhysical.Application

/-- Consecutive checks of Bound_Worker. The text is the complete original
pool. Neither the declaration prefix nor the body prefix includes Main. -/
structure BoundWorker (text : Text) (info : Metadata) (w : Worker) : Prop where
  declaration : inUnit w.declaration (info.units .packageSpecification) = true
  completion : inUnit w.completion (info.units .packageBody) = true
  closing : inUnit w.closing (info.units .packageBody) = true
  objectName : inUnit w.objectName (info.units .packageBody) = true
  operationName : inUnit w.operationName (info.units .packageBody) = true
  opened : sameName text w.completion w.declaration = true
  closed : sameName text w.closing w.declaration = true
  owner : sameName text w.objectName info.protectedObject = true
  positive : 1 ≤ w.target
  bound : w.target ≤ info.protectedRoutineCount
  operation : sameName text w.operationName (info.routineAt w.target).specName = true

namespace WorkerSpans

set_option maxRecDepth 4096

theorem same_flip (text : Text) (a b : NameSpan) : sameName text a b = sameName text b a := by
  apply Bool.eq_iff_iff.mpr
  simp only [sameName, Bool.and_eq_true]
  exact ⟨fun h => ⟨⟨h.1.2, h.1.1⟩, Predicate.equalName_symm h.2⟩,
    fun h => ⟨⟨h.1.2, h.1.1⟩, Predicate.equalName_symm h.2⟩⟩

private theorem span {text : Source} {name}
    (valid : validName (metadataText text) name = true) :
    1 ≤ name.first ∧ name.first < name.after ∧ name.after ≤ text.length + 1 :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1).2.2.2

private theorem first_name {text a b} (ok : sameName text a b = true) :
    validName text a = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

private theorem valid_append {text : Source} {name} (rest : Source)
    (valid : validName (metadataText text) name = true)
    (size : (text ++ rest).length ≤ maxSourceLength) :
    validName (metadataText (text ++ rest)) name = true := by
  obtain ⟨lo, nonempty, hi⟩ := span valid
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨rfl, ?_, size, lo, nonempty, ?_⟩, ?_⟩
  · change 0 < (text ++ rest).length
    rw [List.length_append]
    omega
  · change name.after ≤ (text ++ rest).length + 1
    rw [List.length_append]
    omega
  · dsimp only [metadataText, ApplicationUnits.Native.SourceValue.slice]
    rw [List.drop_append_of_le_length (by omega : ((name.first : Int) - 1).toNat ≤ text.length)]
    rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    exact (Bool.and_eq_true_iff.mp valid).2

private theorem canonical_append {text : Source} {name} (rest : Source)
    (valid : validName (metadataText text) name = true) :
    Named.canonicalName (text ++ rest) name.first name.after =
    Named.canonicalName text name.first name.after := by
  obtain ⟨lo, nonempty, hi⟩ := span valid
  unfold Named.canonicalName Named.span Cursor.remaining
  rw [List.drop_append_of_le_length (by omega : name.first - 1 ≤ text.length)]
  rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]

private theorem same_iff {text : Source} {a b}
    (left : validName (metadataText text) a = true)
    (right : validName (metadataText text) b = true) :
    sameName (metadataText text) a b = true ↔
    Named.canonicalName text a.first a.after = Named.canonicalName text b.first b.after := by
  obtain ⟨lo, lt, hi⟩ := span left
  obtain ⟨lo', lt', hi'⟩ := span right
  rw [sameName, left, right]
  exact Named.equalName_iff text _ _ _ _ lo (Nat.le_of_lt lt) hi lo' (Nat.le_of_lt lt') hi'

variable {sources : Bundle} {ctx : CurrentTools.Context}

private theorem full_name {kind : ApplicationUnits.UnitKind} {a b}
    (valid : sources.Valid)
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
  apply Bool.eq_iff_iff.mpr
  rw [same_iff (valid_append rest left size) (valid_append rest right size),
    canonical_append rest left, canonical_append rest right, same_iff left right]

private theorem full {kind : ApplicationUnits.UnitKind} {a b} (valid : sources.Valid)
    (same : sameName (metadataText (sources.prefix kind)) a b = true) :
    sameName (metadataText (sources.pool.take sources.used)) a b = true := by
  have names := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp same).1)
  exact (full_name valid names.1 names.2).trans same

/-- Propagate a lower bound only on the live continuation. A failed
separator returns zero and cannot restart the next task at byte one. -/
private def Advance (p q : Nat) : Prop := q ≠ 0 → p ≠ 0 ∧ p ≤ q

private theorem Advance.trans {p q r} (left : Advance p q) (right : Advance q r) :
    Advance p r := by
  intro h
  obtain ⟨hq, qr⟩ := right h
  exact ⟨(left hq).1, Nat.le_trans (left hq).2 qr⟩

private theorem skip (text : Source) (p : Nat) : Advance p (Reader.next text p) := by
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

private theorem identifier_step (text : Source) (p : Nat) :
    Advance p (identifier text p).first ∧ Advance p (identifier text p).after := by
  dsimp only [identifier]
  split
  · exact ⟨fun no => False.elim (no rfl), fun no => False.elim (no rfl)⟩
  · rename_i live
    have entered := Compose.Expressions.model_name_advances text _ live
    exact ⟨skip text p, (skip text p).trans (fun _ =>
      ⟨Nat.ne_of_gt entered.1, Nat.le_of_lt entered.2⟩)⟩

private theorem keyword (text : Source) (p : Nat) (s : String) : Advance p (word text p s) := by
  dsimp only [word]
  split
  · exact (identifier_step text p).2
  · exact fun no => False.elim (no rfl)

private theorem punctuation (text : Source) (p : Nat) (c : Char) : Advance p (mark text p c) := by
  dsimp only [mark]
  split
  · rename_i yes
    exact (skip text p).trans (fun _ => ⟨Nat.ne_of_gt yes.1, Nat.le_succ _⟩)
  · exact fun no => False.elim (no rfl)

private theorem declared_from (text : Source) (p : Nat) :
    Advance p (identifier text (word text p "task")).first :=
  (keyword text p "task").trans (identifier_step text _).1

private theorem choice {text info a b one two}
    (present : chooseDeclarations text info a b one two ≠ []) :
    chooseDeclarations text info a b one two = [a] ∨
      chooseDeclarations text info a b one two = [a,b] := by
  unfold chooseDeclarations at present ⊢
  dsimp only at present ⊢
  split at present
  · contradiction
  rename_i header
  rw [ite_eq_right header]
  split at present
  · contradiction
  rename_i first
  rw [ite_eq_right first]
  split
  · exact .inl rfl
  · rename_i pair
    rw [ite_eq_right pair] at present
    split at present
    · rename_i both
      exact .inr (ite_eq_left both)
    · contradiction

private theorem declarations_order {text p info}
    (present : declarations text p info ≠ []) :
    (∀ d ∈ declarations text p info, p ≤ d.first) ∧
    (declarations text p info).Pairwise (fun a b => a.after ≤ b.first) := by
  have names (d) (member : d ∈ declarations text p info) :
      validName (metadataText text) d = true := by
    have permitted := (declarations_shape present).2.2.2.1 d member
    simp only [allowed, Bool.and_eq_true] at permitted
    exact permitted.1.1.1.1
  let first := identifier text (word text p "task")
  let q := mark text first.after ';'
  let second := identifier text (word text q "task")
  have alternatives : declarations text p info = [first] ∨
      declarations text p info = [first, second] := by
    unfold declarations at present
    exact choice present
  have selected : first ∈ declarations text p info := by
    rcases alternatives with single | pair
    · rw [single]; exact .head _
    · rw [pair]; exact .head _
  have firstSpan := span (names first selected)
  have start : p ≤ first.first := (declared_from text p (Nat.ne_of_gt firstSpan.1)).2
  rcases alternatives with single | pair
  · simp [single, start]
  · have secondSpan := span (names second (by rw [pair]; simp))
    have later : first.after ≤ second.first :=
      ((punctuation text first.after ';').trans (declared_from text q) (Nat.ne_of_gt secondSpan.1)).2
    have last := Nat.le_trans start (Nat.le_trans (Nat.le_of_lt firstSpan.2.1) later)
    simp [pair, start, later, last]

structure Inside (text : Source) (info : Metadata) (w : Worker) : Prop where
  bound : Reader.Bound text info w.declaration w
  opened : w.completion.after ≤ w.objectName.first
  called : w.objectName.after ≤ w.operationName.first
  closed : w.operationName.after ≤ w.closing.first

private theorem checked_fields {text info decl name obj op closing p w q}
    (ok : checkBody text info decl name obj op closing p = some (w,q)) :
    w.completion = name ∧ w.objectName = obj ∧ w.operationName = op ∧ w.closing = closing ∧ q = p := by
  unfold checkBody at ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem body_order {text p info d w q}
    (parsed : readBody text p info d = some (w,q)) :
    Advance p w.completion.first ∧ Inside text info w ∧ Advance w.closing.after q := by
  have h := readBody_sound parsed
  have target := h.1
  have obj := span (first_name target.2.2.2.2.2)
  have op := span (first_name target.2.2.2.2.1)
  have ending := span (first_name h.2.2.2)
  have bound : Reader.Bound text info w.declaration w := by rw [h.2.1]; exact h
  unfold readBody at parsed
  obtain ⟨opened, owner, action, closed, cursor⟩ := checked_fields parsed
  refine ⟨?_, ⟨bound, ?_, ?_, ?_⟩, ?_⟩
  · rw [opened]
    exact ((keyword text p "task").trans (keyword text _ "body")).trans (identifier_step text _).1
  · have live := Nat.ne_of_gt obj.1
    rw [owner] at live ⊢
    rw [opened]
    exact ((((keyword text _ "is").trans (keyword text _ "begin")).trans
      (keyword text _ "loop")).trans (identifier_step text _).1 live).2
  · have live := Nat.ne_of_gt op.1
    rw [action] at live ⊢
    rw [owner]
    exact ((punctuation text _ '.').trans (identifier_step text _).1 live).2
  · have live := Nat.ne_of_gt ending.1
    rw [closed] at live ⊢
    rw [action]
    exact ((((((punctuation text _ ';').trans (keyword text _ "end")).trans
      (keyword text _ "loop")).trans (punctuation text _ ';')).trans (keyword text _ "end")).trans
      (identifier_step text _).1 live).2
  · rw [cursor, closed]
    exact punctuation text _ ';'

private theorem sequence {text info p ds ws}
    (read : StaticTasks.Native.Traversal text info p ds ws) :
    (∀ w ∈ ws, p ≠ 0 ∧ p ≤ w.completion.first ∧ Inside text info w) ∧
      ws.Pairwise (fun u v => u.closing.after ≤ v.completion.first) := by
  induction read with
  | done => exact ⟨by simp, .nil⟩
  | @step p q d ds w ws _ parsed _ _ ih =>
    obtain ⟨beginAt, source, after⟩ := body_order parsed
    have live := span (first_name source.bound.2.2.1)
    have start := beginAt (Nat.ne_of_gt live.1)
    have between (v : Worker) (member : v ∈ ws) : w.closing.after ≤ v.completion.first :=
      Nat.le_trans (after (ih.1 v member).1).2 (ih.1 v member).2.1
    refine ⟨?_, .cons between ih.2⟩
    intro v member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨start.1, start.2, source⟩
    · have owner := span (first_name source.bound.1.2.2.2.2.2)
      have call := span (first_name source.bound.1.2.2.2.2.1)
      have ending := span (first_name source.bound.2.2.2)
      have a := source.opened
      have b := source.called
      have c := source.closed
      have d := between v later
      exact ⟨start.1, by omega, (ih.1 v later).2.2⟩


theorem spec_units (r : OriginalPrefix ctx sources) : r.spec.info.units = sources.units := by
  have initial {calls : ApplicationPackageDeclarations.SpecificationCalls} {text units first}
      (started : ApplicationPackageDeclarations.specificationStart calls text {units} = .loop first) :
      first.info.units = units := by
    dsimp only [ApplicationPackageDeclarations.specificationStart] at started
    split at started
    · contradiction
    · split at started
      · contradiction
      · cases started
        rfl
  rw [← r.declared]
  exact (Specification.read_post ..).1.trans (initial r.entered)

private theorem body_start (r : OriginalPrefix ctx sources) :
    (sources.units .packageBody).first ≤ r.completed.globals.position := by
  have start := ActionSource.unit_start_positions (reader := ctx.booleans.condition)
    (completion := PackageReaders.completion (.packed sources .packageBody) (bodyLength r.valid.1)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary) r.started
  rw [spec_units r] at start
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, advanced, cursor⟩ := r.body.source
  rw [cursor]
  exact Nat.le_of_lt (Nat.lt_trans start.1 advanced)

private theorem in_unit {kind : ApplicationUnits.UnitKind} {name : NameSpan}
    (valid : sources.Valid) (origin : (sources.units kind).first ≤ name.first)
    (named : validName (metadataText (sources.prefix kind)) name = true) :
    inUnit name (sources.units kind) = true := by
  obtain ⟨_, nonempty, bounded⟩ := span named
  rw [sources.prefix_length valid] at bounded
  have bounds := sources.span_bounds valid kind
  exact decide_eq_true ⟨origin, nonempty, by omega⟩

variable (a : Inventory ctx sources) (w : Worker) (member : w ∈ a.original.workers)

include member in
theorem name_member : w.declaration ∈ a.original.names := by
  rw [← a.order]
  exact List.mem_map.mpr ⟨w, member, rfl⟩

include member in
theorem order :
    a.original.spec.exports.position ≤ w.declaration.first ∧
      w.completion.after ≤ w.objectName.first ∧ w.objectName.after ≤ w.operationName.first ∧
      w.operationName.after ≤ w.closing.first := by
  have inside := ((sequence (StaticTasks.Native.inventory_traversal a)).1 w member).2.2
  exact ⟨(declarations_order a.declared).1 _ (name_member a w member),
    inside.opened, inside.called, inside.closed⟩

theorem pair (u v : Worker) (two : a.original.workers = [u,v]) :
    u.declaration.after ≤ v.declaration.first ∧ u.closing.after ≤ v.completion.first ∧
      sameName (metadataText (sources.pool.take sources.used)) u.declaration v.declaration = false := by
  have decls : a.original.names = [u.declaration, v.declaration] := by rw [← a.order, two]; rfl
  have first := (declarations_order a.declared).2
  have second := (sequence (StaticTasks.Native.inventory_traversal a)).2
  have distinct := (declarations_shape a.declared).2.2.2.2
  unfold OriginalPrefix.names at decls
  rw [decls] at first distinct
  rw [two] at second
  have named (w : Worker) (member : w ∈ a.original.workers) :
      validName (metadataText (sources.prefix .packageSpecification)) w.declaration = true := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
    exact a.named i
  refine ⟨(List.pairwise_cons.mp first).1 _ (by simp),
    (List.pairwise_cons.mp second).1 _ (by simp), ?_⟩
  rw [same_flip, full_name a.original.valid (named v (by rw [two]; simp))
    (named u (by rw [two]; simp))]
  exact (List.pairwise_cons.mp distinct).1 _ (by simp)

include member in
theorem worker :
    BoundWorker (metadataText (sources.pool.take sources.used)) a.original.finalInfo w := by
  have valid := a.original.valid
  obtain ⟨_, entered, inside⟩ := (sequence (StaticTasks.Native.inventory_traversal a)).1 w member
  obtain ⟨⟨positive, bounded, _, _, action, owner⟩, _, opened, closed⟩ := inside.bound
  have named : validName (metadataText (sources.prefix .packageSpecification)) w.declaration = true := by
    obtain ⟨i, eq⟩ := List.mem_iff_get.mp member
    rw [← eq]
    exact a.named i
  have start := Nat.le_trans (body_start a.original) entered
  have obj := Nat.le_trans start (Nat.le_trans (Nat.le_of_lt (span (first_name opened)).2.1) inside.opened)
  have op := Nat.le_trans obj (Nat.le_trans (Nat.le_of_lt (span (first_name owner)).2.1) inside.called)
  have finish := Nat.le_trans op (Nat.le_trans (Nat.le_of_lt (span (first_name action)).2.1) inside.closed)
  refine ⟨?_, ?_, ?_, ?_, ?_, full valid opened, full valid closed, full valid owner,
    positive, bounded, full valid action⟩
  · rw [a.layout]
    exact in_unit valid (by rw [valid.2.1]; exact (span named).1) named
  · rw [a.layout]
    exact in_unit valid start (first_name opened)
  · rw [a.layout]
    exact in_unit valid finish (first_name closed)
  · rw [a.layout]
    exact in_unit valid obj (first_name owner)
  · rw [a.layout]
    exact in_unit valid op (first_name action)

end WorkerSpans

theorem Inventory.bound_worker {ctx : CurrentTools.Context} {sources : Bundle}
    (a : Inventory ctx sources) (w : Worker) (member : w ∈ a.original.workers) :
    BoundWorker ⟨1, sources.pool.take sources.used⟩ a.original.finalInfo w :=
  WorkerSpans.worker a w member

end Silver.Packages.ProtectedObjects.StaticTasks
