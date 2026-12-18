module

public import Silver.PeriodicReader

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Reader
open PackageBindings ApplicationPackageNames

/-- Offsets in the original package prefixes. The declaration identifies
the producer entity. The operation occurrence belongs to its task body. -/
structure Worker where
  declaration : NameSpan
  completion : NameSpan
  closing : NameSpan
  objectName : NameSpan
  operationName : NameSpan
  target : Nat
  timing : Timing := {}
  deriving DecidableEq, Repr

/-- Zero-based worker index. The second row can own the clock only
when the first is ordinary. Clock presence is tested separately. -/
def timedIndex : List Worker → Nat
  | [u, v] => if u.timing.periodMS = 0 ∧ v.timing.periodMS ≠ 0 then 1 else 0
  | _ => 0

def footer (text : Source) (pos : Nat) (unitName : NameSpan) : Bool :=
  let name := identifier text (word text pos "end")
  sameName (metadataText text) name unitName &&
    next text (mark text name.after ';') == text.length + 1

def allowed (text : Source) (name unitName objectName : NameSpan) : Bool :=
  validName (metadataText text) name &&
  !Named.forbiddenName text name.first name.after &&
  !sameName (metadataText text) name unitName &&
  !sameName (metadataText text) name objectName &&
  !["boolean", "integer", "true", "false"].any fun s =>
    Named.nameIs text name.first name.after (s.toList.map Char.toNat)

/-- The only two successful exits of the bounded declaration loop. -/
def chooseDeclarations (text : Source) (info : Metadata) (first second : NameSpan)
    (one two : Bool) : List NameSpan :=
  let unitName : NameSpan := ⟨info.nameFirst, info.nameAfter⟩
  if !info.exports.isEmpty || info.protectedRoutineCount == 0 ||
      info.protectedRoutineCount != info.routines.length ||
      !validName (metadataText text) info.protectedObject then [] else
  if !allowed text first unitName info.protectedObject then [] else
  if one then [first] else
  if allowed text second unitName info.protectedObject &&
      !sameName (metadataText text) second first && two then [first, second] else []

def declarations (text : Source) (start : Nat) (info : Metadata) : List NameSpan :=
  let unitName : NameSpan := ⟨info.nameFirst, info.nameAfter⟩
  let first := identifier text (word text start "task")
  let pos := mark text first.after ';'
  let second := identifier text (word text pos "task")
  chooseDeclarations text info first second (footer text pos unitName)
    (footer text (mark text second.after ';') unitName)

def resolve (text : Source) (operation : NameSpan) (info : Metadata) : Nat :=
  match (List.range info.protectedRoutineCount).find? fun index =>
    sameName (metadataText text) operation (info.routineAt (index + 1)).specName with
  | none => 0
  | some index =>
    let row := info.routineAt (index + 1)
    if row.kind = .procedure ∧ row.count = 0 then index + 1 else 0

def Target (text : Source) (info : Metadata) (worker : Worker) : Prop :=
  1 ≤ worker.target ∧ worker.target ≤ info.protectedRoutineCount ∧
  (info.routineAt worker.target).kind = .procedure ∧ (info.routineAt worker.target).count = 0 ∧
  sameName (metadataText text) worker.operationName (info.routineAt worker.target).specName = true ∧
  sameName (metadataText text) worker.objectName info.protectedObject = true

theorem resolve_sound {text operation info target}
    (found : resolve text operation info = target) (present : target ≠ 0) :
    1 ≤ target ∧ target ≤ info.protectedRoutineCount ∧
    (info.routineAt target).kind = .procedure ∧ (info.routineAt target).count = 0 ∧
    sameName (metadataText text) operation (info.routineAt target).specName = true := by
  unfold resolve at found
  split at found
  · exact (present found.symm).elim
  · rename_i index selected
    have matchedName := List.find?_some selected
    have bound := List.mem_range.mp (List.mem_of_find?_eq_some selected)
    dsimp only at found
    split at found
    · rename_i typed
      subst target
      exact ⟨Nat.succ_pos _, bound, typed.1, typed.2, matchedName⟩
    · exact (present found.symm).elim

/-- The resolved call must belong to this singleton. Keep the four tests
in native order. The cursor after the last semicolon is checked by the
next iteration or the unit footer. -/
def checkBody (text : Source) (info : Metadata) (decl name receiver operation closing : NameSpan)
    (periodic timed : Bool) (timing : Timing) (after : Nat) : Option (Worker × Nat) :=
  if sameName (metadataText text) name decl then
    if sameName (metadataText text) receiver info.protectedObject then
      let target := resolve text operation info
      if target = 0 ∨ timed ≠ (periodic && target == 1) then none else
      if sameName (metadataText text) closing decl then
        some (⟨decl, name, closing, receiver, operation, target, timing⟩, after)
      else none
    else none
  else none

def readBody (periodic : Bool) (text : Source) (start : Nat) (info : Metadata) (decl : NameSpan) :
    Option (Worker × Nat) :=
  let name := identifier text (word text (word text start "task") "body")
  let timed := usesTime periodic text name.after
  let head := readPrefix text name.after timed
  let receiver := identifier text head.after
  let operation := identifier text (mark text receiver.after '.')
  let p := word text (mark text operation.after ';') "end"
  let p := if timed then word text (mark text (word text p "if") ';') "end" else p
  let q := mark text (word text p "loop") ';'
  let closing := identifier text (word text q "end")
  checkBody text info decl name receiver operation closing periodic timed head.timing
    (mark text closing.after ';')

def Bound (text : Source) (info : Metadata) (decl : NameSpan) (worker : Worker) : Prop :=
  Target text info worker ∧ worker.declaration = decl ∧
  sameName (metadataText text) worker.completion decl = true ∧
  sameName (metadataText text) worker.closing decl = true

private theorem checkBody_sound {text info decl name receiver operation closing periodic timed timing pos worker after}
    (read : checkBody text info decl name receiver operation closing periodic timed timing pos = some (worker, after)) :
    Bound text info decl worker ∧ timed = (periodic && worker.target == 1) ∧
      worker.completion = name := by
  unfold checkBody at read
  dsimp only at read
  split at read <;> try contradiction
  rename_i opened
  split at read <;> try contradiction
  rename_i owner
  split at read <;> try contradiction
  rename_i present
  split at read <;> try contradiction
  rename_i closed
  cases read
  obtain ⟨positive,bound,kind,arity,matched⟩ := resolve_sound rfl (not_or.mp present).1
  exact ⟨⟨⟨positive,bound,kind,arity,matched,owner⟩, rfl, opened, closed⟩,
    Decidable.byContradiction (not_or.mp present).2, rfl⟩

theorem readBody_sound {periodic text start info decl worker after}
    (read : readBody periodic text start info decl = some (worker, after)) :
    Bound text info decl worker := by
  unfold readBody at read
  exact (checkBody_sound read).1

theorem readBody_role {periodic text start info decl worker after}
    (read : readBody periodic text start info decl = some (worker, after)) :
    usesTime periodic text worker.completion.after = (periodic && worker.target == 1) := by
  unfold readBody at read
  have role := (checkBody_sound read).2
  rw [role.2]
  exact role.1

def bodies (periodic : Bool) (text : Source) (info : Metadata) : List NameSpan → Nat → Option (List Worker)
  | [], pos =>
    if footer text pos ⟨info.nameFirst, info.nameAfter⟩ then some [] else none
  | decl :: rest, pos => do
    let (worker, after) ← readBody periodic text pos info decl
    return worker :: (← bodies periodic text info rest after)

theorem bodies_sound {periodic text info declarations pos workers}
    (read : bodies periodic text info declarations pos = some workers) :
    workers.map Worker.declaration = declarations ∧
    ∀ w ∈ workers, Target text info w := by
  induction declarations generalizing pos workers with
  | nil =>
    simp only [bodies] at read
    split at read <;> simp_all
  | cons d ds ih =>
    simp only [bodies, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at read
    obtain ⟨⟨w, nextPos⟩, first, rest, remaining, rfl⟩ := read
    obtain ⟨order, valid⟩ := ih remaining
    obtain ⟨target, name, _⟩ := readBody_sound first
    refine ⟨by simp [name, order], ?_⟩
    intro v member
    rcases List.mem_cons.mp member with rfl | later
    · exact target
    · exact valid v later

def completions (text : Source) (start : Nat) (info : Metadata) (declared : List NameSpan)
    (periodic : Bool) :
    List Worker :=
  if declared.isEmpty || info.completed != info.protectedRoutineCount ||
      info.routines.length != info.protectedRoutineCount ||
      info.states.length != info.protectedStateCount ||
      (periodic && restricted text info declared) then []
  else (bodies periodic text info declared start).getD []

theorem completions_sound {text start info declared periodic}
    (present : completions text start info declared periodic ≠ []) :
    (completions text start info declared periodic).map Worker.declaration = declared ∧
    ∀ w ∈ completions text start info declared periodic, Target text info w := by
  unfold completions at present ⊢
  split at present
  · contradiction
  rename_i allowed
  rw [ite_eq_right allowed]
  cases read : bodies periodic text info declared start with
  | none => simp [read] at present
  | some _ => exact bodies_sound read

def Shape (text : Source) (info : Metadata) (ds : List NameSpan) : Prop :=
  info.exports = [] ∧ info.protectedRoutineCount = info.routines.length ∧
  (ds.length = 1 ∨ ds.length = 2) ∧
  (∀ a ∈ ds, allowed text a ⟨info.nameFirst, info.nameAfter⟩ info.protectedObject = true) ∧
  ds.Pairwise (fun a b => sameName (metadataText text) b a = false)

private theorem choose_shape {text info a b one two}
    (present : chooseDeclarations text info a b one two ≠ []) :
    Shape text info (chooseDeclarations text info a b one two) := by
  unfold chooseDeclarations at present ⊢
  dsimp only at present ⊢
  split at present
  · contradiction
  rename_i header
  rw [ite_eq_right header]
  simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at header
  have noExports : info.exports = [] :=
    List.isEmpty_iff.mp (Bool.of_not_eq_false header.1.1.1)
  have count : info.protectedRoutineCount = info.routines.length :=
    Decidable.byContradiction header.1.2
  split at present
  · contradiction
  rename_i first
  rw [ite_eq_right first]
  simp only [Bool.not_eq_true', Bool.not_eq_false] at first
  refine ⟨noExports, count, ?_⟩
  split
  · simp [first]
  · rename_i single
    rw [ite_eq_right single] at present
    split at present
    · rename_i pair
      rw [ite_eq_left pair]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at pair
      simp [first, pair.1.1, pair.1.2]
    · contradiction

theorem declarations_shape {text start info}
    (present : declarations text start info ≠ []) :
    Shape text info (declarations text start info) := by
  unfold declarations at present
  exact choose_shape present

end Silver.Packages.ProtectedObjects.StaticTasks.Reader
