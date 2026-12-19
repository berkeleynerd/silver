module

public import Silver.ScalarWorkerAdmission
public import Silver.ScalarWorkerReaderPacked
public import Silver.ScalarWorkerPolicyChecks
public import Silver.ScalarWorkerBoundSignatures
public import Silver.ScalarWorkerCalls

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers
open PackageBindings ApplicationPackageNames ApplicationUnits StaticTasks
open ScalarFunctions.Initializers.MainPhysical.Application

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def Report.sites (s : ScalarReader.Sites) : Report.Sites :=
  ⟨s.request, s.candidate, s.takeActual, s.assignmentTarget, s.functionName, s.functionActual,
    s.publishObject, s.publishName, s.publishActual⟩

private def adjacent : List NameSpan → Prop
  | a :: b :: tail => a.after ≤ b.first ∧ adjacent (b :: tail)
  | _ => True

private theorem steps {xs : List NameSpan} (h : xs.Pairwise (fun a b => a.after ≤ b.first)) :
    adjacent xs := by
  induction xs with
  | nil => trivial
  | cons a tail ih =>
    cases tail with
    | nil => trivial
    | cons b rest =>
      have pair := List.pairwise_cons.mp h
      exact ⟨pair.1 _ (.head _), ih pair.2⟩

namespace Admission.Inventory
variable {ctx : CurrentTools.Context} {sources : Bundle} (a : Inventory ctx sources)

/-- Both projections are total because admission parsed two original
declarations and exactly two corresponding completions. -/
def raw (first : Bool) : ScalarReader.Worker :=
  a.original.workers[if first then 0 else 1]'(by
    rw [(roles a).2.two]
    cases first <;> decide)

theorem original_pair : a.original.workers = [a.raw true, a.raw false] :=
  List.eq_getElem_of_length_eq_two _ (roles a).2.two

theorem original_member (first : Bool) : a.raw first ∈ a.original.workers := by
  rw [a.original_pair]
  cases first <;> simp

theorem index (first : Bool) :
    a.raw first = a.member (if first then 0 else 1) := by cases first <;> rfl

def workerFirst := a.computingFirst

def reportSource : Report.Source :=
  ⟨a.original.finalInfo, (a.raw true).toWorker, (a.raw false).toWorker,
    Report.sites (a.raw a.workerFirst).scalar, a.workerFirst⟩

theorem tasks (first : Bool) :
    a.reportSource.task first = (a.raw first).toWorker := by cases first <;> rfl

theorem original_roles :
    (a.raw a.workerFirst).target = 2 ∧ (a.raw (!a.workerFirst)).target = 1 := by
  have either := (roles a).2.roles
  rw [a.original_pair] at either
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at either
  rcases either with ⟨u,v⟩ | ⟨u,v⟩ <;> simp [workerFirst, computingFirst, show a.member 0 = a.raw true by rfl, u, v]

theorem worker :
    a.reportSource.worker = (a.raw a.workerFirst).toWorker := a.tasks a.workerFirst

theorem feeder :
    a.reportSource.feeder = (a.raw (!a.workerFirst)).toWorker := a.tasks (!a.workerFirst)

theorem untimed (first : Bool) : (a.raw first).timing = {} :=
  ((roles a).2.bound _ (a.original_member first)).untimed

theorem feed_empty : (a.raw (!a.workerFirst)).scalar = {} := by
  rcases ((roles a).2.bound _ (a.original_member (!a.workerFirst))).role with h | h
  · exact h.2
  · have target := a.original_roles.2
    omega

theorem declared :
    a.original.toStart.names = [a.reportSource.first.declaration, a.reportSource.second.declaration] := by
  have ds := (roles a).2.names
  rw [a.original_pair] at ds
  exact ds.symm

theorem disjoint :
    sameName (metadataText (sources.pool.take sources.used)) a.reportSource.first.declaration
      a.reportSource.second.declaration = false := by
  have names := (roles a).1.full_distinct a.original.valid
  rw [a.declared] at names
  exact (List.pairwise_cons.mp names).1 _ (.head _)

theorem chronology (first : Bool) :
    (a.raw first).names.Pairwise (fun x y => x.after ≤ y.first) := by
  obtain ⟨_, ordered, _⟩ := (roles a).2.order
  have both := ordered.disjoint
  rw [a.original_pair] at both
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.pairwise_append] at both
  cases first
  · exact both.2.1
  · exact both.1

theorem links (first : Bool) :
    ∀ pair ∈ (a.raw first).links a.original.finalInfo,
      sameName (metadataText (sources.pool.take sources.used)) pair.1 pair.2 = true :=
  (roles a).2.full_bindings a.original.valid _ (a.original_member first)

/-- Every physical site and spelling used by the report comes directly
from the parsed worker, lifted from the body prefix to the complete
original input. No report or graph evidence is used in this step. -/
theorem ordered :
    a.reportSource.Ordered (metadataText (sources.pool.take sources.used)) := by
  let w := a.raw a.workerFirst
  have target : w.target = 2 := a.original_roles.1
  have seq : adjacent w.names := steps (a.chronology a.workerFirst)
  simp only [ScalarReader.Worker.names, target, ↓reduceIte, ScalarReader.locals,
    ScalarReader.actuals, List.cons_append, List.nil_append, adjacent] at seq
  obtain ⟨beginning, declarations, objectName, _, take, assignment, fn, arg, obj, pub, actual, stop, _⟩ := seq
  have same : ∀ pair ∈ w.links a.original.finalInfo,
      sameName (metadataText (sources.pool.take sources.used)) pair.1 pair.2 = true :=
    a.links a.workerFirst
  simp only [ScalarReader.Worker.links, target, ↓reduceIte, List.cons_append,
    List.nil_append, List.forall_mem_cons] at same
  obtain ⟨_, _, _, input, dest, callee, param, singleton, publish, value, _⟩ := same
  have distinct := (roles a).2.private_pair a.original.valid _ (a.original_member a.workerFirst) target
  unfold Report.Source.Ordered
  rw [a.worker]
  exact ⟨beginning, declarations, objectName, take, assignment, fn, arg, obj, pub,
    actual, stop, distinct, input, dest, callee, param, singleton, publish, value⟩

theorem different :
    a.reportSource.sites.request.first ≠ a.reportSource.sites.candidate.first := by
  have valid := (roles a).2.valid
  have req := valid (a.raw a.workerFirst).scalar.request
    (List.mem_flatMap.mpr ⟨_, a.original_member a.workerFirst,
      by simp [ScalarReader.Worker.names, a.original_roles.1, ScalarReader.locals]⟩)
  have positive : a.reportSource.sites.request.first < a.reportSource.sites.request.after :=
    (of_decide_eq_true (Bool.and_eq_true_iff.mp req).1).2.2.2.2.1
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le positive a.ordered.2.1)

theorem valid_sites :
    Report.Native.validSites (metadataText (sources.pool.take sources.used)) a.reportSource.info
      a.reportSource.worker a.reportSource.sites = true ∧
    Report.Native.validSites (metadataText (sources.pool.take sources.used)) a.reportSource.info
      a.reportSource.feeder (Report.sites (a.raw (!a.workerFirst)).scalar) = true := by
  have take : a.reportSource.worker.target = 2 := by rw [a.worker]; exact a.original_roles.1
  have feed : a.reportSource.feeder.target = 1 := by rw [a.feeder]; exact a.original_roles.2
  have plain : a.reportSource.worker.timing = {} := by rw [a.worker]; exact a.untimed _
  have ordinary : a.reportSource.feeder.timing = {} := by rw [a.feeder]; exact a.untimed _
  exact ⟨(Report.ordered_iff _ _ take plain).mpr a.ordered,
    (Report.feeder_iff _ _ feed ordinary _).mpr (by rw [a.feed_empty]; rfl)⟩

/-- The report eligibility shortcut uses only the admitted signatures,
the helper's effect checks and the two parsed roles. In particular it
never guesses a role from the order of the entity table. -/
theorem report_shape :
    Report.recipe.accepts a.reportSource = true := by
  have callSlots := a.signatures
  simp only [Admission.signatures, Bool.and_eq_true, decide_eq_true_eq] at callSlots
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, actions⟩, routines⟩, parameters⟩, _⟩, slots⟩, kind⟩, _⟩, _⟩, _⟩ := callSlots
  have op1 := List.all_eq_true.mp slots 1 (by decide)
  have op2 := List.all_eq_true.mp slots 2 (by decide)
  have op3 := List.all_eq_true.mp slots 3 (by decide)
  simp only [slot, Bool.and_eq_true, decide_eq_true_eq] at op1 op2 op3
  have checked := a.original.checked
  simp only [Admission.actions, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, reads⟩, writes⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := checked
  unfold Report.Recipe.accepts
  apply decide_eq_true
  rw [a.worker, a.feeder]
  exact ⟨actions, routines, parameters, kind, op3.1.1.1.1.2, op3.1.1.1.1.1.2,
    reads, writes, op1.1.1.1.2, op2.1.1.1.2, op3.1.1.1.2,
    a.original_roles.1, a.original_roles.2, a.untimed _, a.untimed _⟩

end Admission.Inventory
end Silver.Packages.ProtectedObjects.ScalarWorkers
