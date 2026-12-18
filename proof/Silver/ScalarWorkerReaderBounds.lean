module

public import Silver.ScalarWorkerReader
public import Silver.PeriodicSourcePositions

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.ScalarReader

open PackageBindings ApplicationPackageNames
open Reader (identifier footer)
open Native (scan)
open WorkerSpans (Advance scan_step identifier_step)

set_option maxRecDepth 8192

/-- Adjacent captures are connected by the exact lexical steps of the
reader. A failed mark or keyword can never restart at the first byte. -/
def Path (start : Nat) (names : List NameSpan) (stop : Nat) : Prop :=
  match names with
  | [] => Advance start stop
  | n :: ns => Advance start n.first ∧ Path n.after ns stop

theorem Path.append {a b c : Nat} {xs ys : List NameSpan}
    (l : Path a xs b) (r : Path b ys c) : Path a (xs ++ ys) c := by
  induction xs generalizing a with
  | nil =>
    cases ys with
    | nil => exact Advance.trans l r
    | cons y ys => exact ⟨Advance.trans l r.1, r.2⟩
  | cons x xs ih => exact ⟨l.1, ih l.2⟩

theorem Path.prepend {a b c : Nat} {xs : List NameSpan}
    (r : Path b xs c) (l : Advance a b) : Path a xs c := by
  exact Path.append (xs := []) l r

private theorem named {t a b} (h : sameName t a b = true) : validName t a = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

private theorem span {text : Source} {s : NameSpan} (h : validName (metadataText text) s = true) :
    0 < s.first ∧ s.first < s.after ∧ s.after ≤ text.length + 1 :=
  (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2.2.2

structure Ordered (start : Nat) (names : List NameSpan) (stop : Nat) : Prop where
  advanced : start ≤ stop
  between : ∀ n ∈ names, start ≤ n.first ∧ n.after ≤ stop
  disjoint : names.Pairwise (fun a b => a.after ≤ b.first)

theorem Path.ordered {text : Source} {p q ns} (path : Path p ns q) (live : q ≠ 0)
    (checked : ∀ n ∈ ns, validName (metadataText text) n = true) : Ordered p ns q := by
  induction ns generalizing p with
  | nil => exact ⟨(path live).2, by simp, .nil⟩
  | cons n ns ih =>
    have here := span (checked n (.head _))
    have start := (path.1 (Nat.ne_of_gt here.1)).2
    have rest := ih path.2 (fun x h => checked x (.tail _ h))
    have low := Nat.le_trans start (Nat.le_of_lt here.2.1)
    refine ⟨Nat.le_trans low rest.advanced, ?_, .cons (fun x h => (rest.between x h).1) rest.disjoint⟩
    intro x member
    rcases List.mem_cons.mp member with rfl | h
    · exact ⟨start, rest.advanced⟩
    · exact ⟨Nat.le_trans low (rest.between x h).1, (rest.between x h).2⟩

def localNames : Option (NameSpan × NameSpan) → List NameSpan
  | none => []
  | some (x,y) => [x,y]

def locals : Option Sites → List NameSpan
  | none => []
  | some s => [s.request,s.candidate]

def actuals : Option Sites → List NameSpan
  | none => []
  | some s => [s.takeActual,s.assignmentTarget,s.functionName,s.functionActual,
      s.publishObject,s.publishName,s.publishActual]

def Parsed.names (p : Parsed) : List NameSpan :=
  p.completion :: (locals p.sites ++ p.objectName :: p.operationName ::
    (actuals p.sites ++ [p.closing]))

def Worker.names (w : Worker) : List NameSpan :=
  let extra := if w.target = 2 then some w.scalar else none
  w.completion :: (locals extra ++ w.objectName :: w.operationName ::
    (actuals extra ++ [w.closing]))

theorem Parsed.worker_names (p : Parsed) (d : NameSpan) : (p.worker d).names = p.names := by
  cases p with
  | mk c obj op sites last q => cases sites <;> rfl

private theorem local_valid {text x info ds} (h : privateName text x info ds = true) :
    validName (metadataText text) x = true := by
  simp only [privateName, Reader.allowed, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1

theorem Bound.valid {text info ds w} (h : Bound text info ds w) :
    ∀ n ∈ w.names, validName (metadataText text) n = true := by
  have a := named h.opened
  have b := named h.owner
  have c := named h.operation
  have d := named h.closed
  rcases h.role with ⟨target,_⟩ | ⟨target,s⟩
  · simp [Worker.names, target, locals, actuals, a, b, c, d]
  · simp [Worker.names, target, locals, actuals, a, b, c, d,
      local_valid s.request, local_valid s.candidate, named s.take, named s.write, named s.compute,
      named s.input, named s.owner, named s.publish, named s.output]

attribute [local irreducible] Native.scan Reader.identifier

private theorem capture (text : Source) (pos : Nat) (steps : List Native.Token) :
    Advance pos (identifier text (scan text pos steps)).first :=
  (scan_step text pos steps).trans (identifier_step text _).1

theorem Grammar.variables_path (g : Grammar) (text : Source) (p : Nat) :
    let vars := g.variables text p
    Path p (localNames vars.1) vars.2 := by
  dsimp only [variables]
  split
  · exact fun h => ⟨h, Nat.le_refl _⟩
  · exact ⟨(identifier_step text p).1, capture text _ g.localType, scan_step text _ g.localType⟩

theorem Grammar.statements_path (g : Grammar) (text : Source) (p : Nat)
    (vars : Option (NameSpan × NameSpan)) :
    let result := g.statements text p vars
    locals result.1 = localNames vars ∧ Path p (actuals result.1) result.2 := by
  rcases vars with _ | ⟨request,candidate⟩
  · exact ⟨rfl, fun h => ⟨h, Nat.le_refl _⟩⟩
  · exact ⟨rfl, capture text p g.actual, capture text _ g.nextStatement,
      capture text _ g.assign, capture text _ g.actual, capture text _ g.nextStatement,
      capture text _ g.selector, capture text _ g.actual, scan_step text _ g.finishActual⟩

theorem Grammar.parse_path (g : Grammar) (text : Source) (p : Nat) :
    Path p (g.parse text p).names (g.parse text p).after := by
  let first := identifier text (scan text p g.head)
  let vars := g.variables text (scan text first.after g.intro)
  let obj := identifier text (scan text vars.2 g.opening)
  let op := identifier text (scan text obj.after g.selector)
  let results := g.statements text op.after vars.1
  let last := identifier text (scan text (scan text results.2 g.finishLoop) g.finishTask)
  have localsEq : locals results.1 = localNames vars.1 := (g.statements_path text op.after vars.1).1
  have beginAt : Path first.after (locals results.1) vars.2 := by
    rw [localsEq]
    exact (g.variables_path text _).prepend (scan_step text first.after g.intro)
  have finish : Path results.2 [last] (scan text last.after g.separator) :=
    ⟨(scan_step text results.2 g.finishLoop).trans (capture text _ g.finishTask),
      scan_step text last.after g.separator⟩
  have tail := (g.statements_path text op.after vars.1).2.append finish
  exact ⟨capture text p g.head, beginAt.append
    (ys := obj :: op :: (actuals results.1 ++ [last]))
    ⟨capture text vars.2 g.opening, capture text obj.after g.selector, tail⟩⟩

theorem body_path {text start info ds decl w q}
    (read : grammar.readBody text start info ds decl = some (w,q)) :
    Path start w.names q ∧ q ≠ 0 := by
  obtain ⟨worker, after, live, _⟩ := check_sound read
  refine ⟨?_, live⟩
  rw [worker, after, Parsed.worker_names]
  exact grammar.parse_path text start

theorem Complete.valid {text start info ds ws} (h : Complete text start info ds ws) :
    ∀ n ∈ ws.flatMap Worker.names, validName (metadataText text) n = true := by
  intro n member
  obtain ⟨w, present, captured⟩ := List.mem_flatMap.mp member
  exact (h.bound w present).valid n captured

/-- Includes the complete and ordered list of sites from both bodies.
Shadowed selectors, repeated uses of the same declaration and both task
closings remain distinct occurrences on the original input. -/
theorem Complete.order {text start info ds ws} (h : Complete text start info ds ws) :
    ∃ q, Ordered start (ws.flatMap Worker.names) q ∧ footer text q (unitName info) = true := by
  obtain ⟨_, _, u, v, p, q, _, rfl, left, right, closed⟩ := h.original
  obtain ⟨a, _⟩ := body_path left
  obtain ⟨b, live⟩ := body_path right
  refine ⟨q, ?_, closed⟩
  have together : Path start ([u,v].flatMap Worker.names) q := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact a.append b
  exact together.ordered live h.valid

theorem declarations_order {text start info} (h : declarations text start info ≠ []) :
    Ordered start (declarations text start info) (text.length + 1) := by
  have permitted := declarations_shape h
  have valid : ∀ d ∈ declarations text start info, validName (metadataText text) d = true := by
    intro d member
    have name := permitted.names d member
    simp only [Reader.allowed, Bool.and_eq_true] at name
    exact name.1.1.1.1
  apply Path.ordered (text := text) _ (Nat.succ_ne_zero _) valid
  unfold declarations Grammar.declarations at h ⊢
  dsimp only at h ⊢
  obtain ⟨eq, _, shape⟩ := choose_shape h
  rw [eq]
  refine ⟨capture text start grammar.task,
    (scan_step text _ grammar.separator).trans (capture text _ grammar.task), ?_⟩
  intro _
  have second := shape.names _ (.tail _ (.head _))
  simp only [Reader.allowed, Bool.and_eq_true] at second
  obtain ⟨positive, lt, hi⟩ := span second.1.1.1.1
  exact ⟨Nat.ne_of_gt (Nat.lt_trans positive lt), hi⟩

theorem Complete.in_body {sources : ApplicationUnits.Bundle} {start info ds ws}
    (h : Complete (sources.prefix .packageBody) start info ds ws) (valid : sources.Valid)
    (origin : (sources.units .packageBody).first ≤ start) :
    ∀ n ∈ ws.flatMap Worker.names, inUnit n (sources.units .packageBody) = true := by
  obtain ⟨_, ordered, _⟩ := h.order
  intro n member
  obtain ⟨_, nonempty, upper⟩ := span (h.valid n member)
  rw [sources.prefix_length valid] at upper
  have bounds := sources.span_bounds valid .packageBody
  exact decide_eq_true ⟨Nat.le_trans origin (ordered.between n member).1, nonempty, by omega⟩

end Silver.Packages.ProtectedObjects.StaticTasks.ScalarReader
