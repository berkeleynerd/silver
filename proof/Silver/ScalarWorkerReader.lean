module

public import Silver.StaticTaskReader

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.ScalarReader

open PackageBindings ApplicationPackageNames
open Reader (identifier allowed footer)
open Native (scan)

set_option maxRecDepth 8192

/-- The two local declarations and each occurrence in the three statements
have their own span. The first object and operation use the common fields. -/
structure Sites where
  request : NameSpan := {}
  candidate : NameSpan := {}
  takeActual : NameSpan := {}
  assignmentTarget : NameSpan := {}
  functionName : NameSpan := {}
  functionActual : NameSpan := {}
  publishObject : NameSpan := {}
  publishName : NameSpan := {}
  publishActual : NameSpan := {}
  deriving DecidableEq, Repr

structure Worker extends Reader.Worker where
  scalar : Sites := {}
  deriving DecidableEq, Repr

/-- Token lists follow the nested lexical calls of the task reader, in
consumption order. The same operands render the original compiler source. -/
structure Grammar where
  task : List Native.Token
  separator : List Native.Token
  head : List Native.Token
  intro : List Native.Token
  probe : List Native.Token
  localType : List Native.Token
  opening : List Native.Token
  selector : List Native.Token
  actual : List Native.Token
  nextStatement : List Native.Token
  assign : List Native.Token
  finishActual : List Native.Token
  finishLoop : List Native.Token
  finishTask : List Native.Token
  blockWord : String
  loopWord : String

def grammar : Grammar where
  task := [.keyword "task"]
  separator := [.mark ';']
  head := [.keyword "task", .keyword "body"]
  intro := [.keyword "is"]
  probe := [.keyword "begin"]
  localType := [.mark ':', .keyword "integer", .mark ';']
  opening := [.keyword "begin", .keyword "loop"]
  selector := [.mark '.']
  actual := [.mark '(']
  nextStatement := [.mark ')', .mark ';']
  assign := [.pair ':']
  finishActual := [.mark ')']
  finishLoop := [.mark ';', .keyword "end", .keyword "loop", .mark ';']
  finishTask := [.keyword "end"]
  blockWord := "begin"
  loopWord := "loop"

/-- An executable check on the already parsed function completion. At
each iteration the body skips trivia, then consumes a whole identifier
or a single non-identifier byte. The closing bound is exclusive. -/
def Grammar.block (g : Grammar) (text : Source) (stop pos : Nat) (seen : Bool) : Bool :=
  if pos = 0 ∨ stop > text.length + 1 then false else
  if pos ≥ stop then seen else
  let p := Cursor.triviaPosition text pos
  if p ≥ stop then seen else
  let name := identifier text p
  if name.first ≠ 0 ∧ name.after > p then
    if Named.nameIs text name.first name.after (g.loopWord.toList.map Char.toNat) then false
    else g.block text stop name.after
      (seen || Named.nameIs text name.first name.after (g.blockWord.toList.map Char.toNat))
  else g.block text stop (p + 1) seen
termination_by stop - pos
decreasing_by
  all_goals
    have lower := (Cursor.triviaPosition_bounds text pos (by omega) (by omega)).1
    try dsimp (config := {zetaDelta := true}) only at *
    omega

def Grammar.loopFreeBlock (g : Grammar) (text : Source) (item : Routine) : Bool :=
  g.block text item.bodyAfter item.bodyFirst false

def unitName (info : Metadata) : NameSpan := ⟨info.nameFirst, info.nameAfter⟩

def choose (text : Source) (info : Metadata) (a b : NameSpan) (closed : Bool) : List NameSpan :=
  if info.protectedRoutineCount = 3 ∧ info.routines.length = 4 ∧
      allowed text a (unitName info) info.protectedObject ∧
      allowed text b (unitName info) info.protectedObject ∧
      sameName (metadataText text) a b = false ∧
      sameName (metadataText text) a (info.routineAt 4).specName = false ∧
      sameName (metadataText text) b (info.routineAt 4).specName = false ∧ closed
  then [a,b] else []

def Grammar.declarations (g : Grammar) (text : Source) (start : Nat) (info : Metadata) :
    List NameSpan :=
  let a := identifier text (scan text start g.task)
  let b := identifier text (scan text (scan text a.after g.separator) g.task)
  choose text info a b (footer text (scan text b.after g.separator) (unitName info))

def declarations := grammar.declarations

structure Shape (text : Source) (info : Metadata) (ds : List NameSpan) : Prop where
  protectedCount : info.protectedRoutineCount = 3
  routineCount : info.routines.length = 4
  two : ds.length = 2
  names : ∀ d ∈ ds, allowed text d (unitName info) info.protectedObject = true
  distinct : ds.Pairwise (fun a b => sameName (metadataText text) a b = false)
  fresh : ∀ d ∈ ds, sameName (metadataText text) d (info.routineAt 4).specName = false

theorem choose_shape {text info a b closed} (h : choose text info a b closed ≠ []) :
    choose text info a b closed = [a,b] ∧ closed = true ∧ Shape text info [a,b] := by
  unfold choose at h ⊢
  split at h
  · rename_i accepted
    rw [ite_eq_left accepted]
    obtain ⟨n, r, left, right, distinct, freshA, freshB, done⟩ := accepted
    exact ⟨rfl, done, n, r, rfl, by simp [left, right], by simp [distinct], by simp [freshA, freshB]⟩
  · contradiction

theorem declarations_shape {text start info} (present : declarations text start info ≠ []) :
    Shape text info (declarations text start info) := by
  unfold declarations Grammar.declarations at present ⊢
  dsimp only at present ⊢
  obtain ⟨eq, _, result⟩ := choose_shape present
  rw [eq]
  exact result

def privateName (text : Source) (name : NameSpan) (info : Metadata)
    (declared : List NameSpan) : Bool :=
  allowed text name (unitName info) info.protectedObject &&
    !sameName (metadataText text) name (info.routineAt 4).specName &&
    declared.all fun d => !sameName (metadataText text) name d

def bindings (text : Source) (info : Metadata) (declared : List NameSpan) (s : Sites) : Bool :=
  privateName text s.request info declared &&
  privateName text s.candidate info declared &&
  !sameName (metadataText text) s.request s.candidate &&
  sameName (metadataText text) s.takeActual s.request &&
  sameName (metadataText text) s.assignmentTarget s.candidate &&
  sameName (metadataText text) s.functionName (info.routineAt 4).specName &&
  sameName (metadataText text) s.functionActual s.request &&
  sameName (metadataText text) s.publishObject info.protectedObject &&
  sameName (metadataText text) s.publishName (info.routineAt 3).specName &&
  sameName (metadataText text) s.publishActual s.candidate

structure BoundSites (text : Source) (info : Metadata) (declared : List NameSpan) (s : Sites) : Prop where
  request : privateName text s.request info declared = true
  candidate : privateName text s.candidate info declared = true
  distinct : sameName (metadataText text) s.request s.candidate = false
  take : sameName (metadataText text) s.takeActual s.request = true
  write : sameName (metadataText text) s.assignmentTarget s.candidate = true
  compute : sameName (metadataText text) s.functionName (info.routineAt 4).specName = true
  input : sameName (metadataText text) s.functionActual s.request = true
  owner : sameName (metadataText text) s.publishObject info.protectedObject = true
  publish : sameName (metadataText text) s.publishName (info.routineAt 3).specName = true
  output : sameName (metadataText text) s.publishActual s.candidate = true

theorem bindings_sound {text info declared s} (checked : bindings text info declared s = true) :
    BoundSites text info declared s := by
  simp only [bindings, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at checked
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := checked
  exact ⟨a,b,c,d,e,f,g,h,i,j⟩

/-- A body without the private frame has no argument, assignment or second
call. Both cases return the cursor just before the last statement semicolon. -/
def Grammar.variables (g : Grammar) (text : Source) (pos : Nat) :
    Option (NameSpan × NameSpan) × Nat :=
  if scan text pos g.probe ≠ 0 then (none, pos) else
  let request := identifier text pos
  let candidate := identifier text (scan text request.after g.localType)
  (some (request, candidate), scan text candidate.after g.localType)

def Grammar.statements (g : Grammar) (text : Source) (pos : Nat) :
    Option (NameSpan × NameSpan) → Option Sites × Nat
  | none => (none, pos)
  | some (request, candidate) =>
    let takeActual := identifier text (scan text pos g.actual)
    let assignmentTarget := identifier text (scan text takeActual.after g.nextStatement)
    let functionName := identifier text (scan text assignmentTarget.after g.assign)
    let functionActual := identifier text (scan text functionName.after g.actual)
    let publishObject := identifier text (scan text functionActual.after g.nextStatement)
    let publishName := identifier text (scan text publishObject.after g.selector)
    let publishActual := identifier text (scan text publishName.after g.actual)
    (some ⟨request, candidate, takeActual, assignmentTarget, functionName, functionActual,
      publishObject, publishName, publishActual⟩, scan text publishActual.after g.finishActual)

structure Parsed where
  completion : NameSpan
  objectName : NameSpan
  operationName : NameSpan
  sites : Option Sites
  closing : NameSpan
  after : Nat

def Grammar.parse (g : Grammar) (text : Source) (start : Nat) : Parsed :=
  let completion := identifier text (scan text start g.head)
  let vars := g.variables text (scan text completion.after g.intro)
  let objectName := identifier text (scan text vars.2 g.opening)
  let operationName := identifier text (scan text objectName.after g.selector)
  let calls := g.statements text operationName.after vars.1
  let closing := identifier text (scan text (scan text calls.2 g.finishLoop) g.finishTask)
  ⟨completion, objectName, operationName, calls.1, closing, scan text closing.after g.separator⟩

def Parsed.worker (p : Parsed) (decl : NameSpan) : Worker :=
  ⟨⟨decl, p.completion, p.closing, p.objectName, p.operationName,
    if p.sites.isSome then 2 else 1, {}⟩, p.sites.getD {}⟩

/-- All comparisons use original name spans. Collapse a missing semicolon
into failure here, exactly when the enclosing reader tests After = 0. -/
def Parsed.check (p : Parsed) (text : Source) (info : Metadata)
    (declared : List NameSpan) (decl : NameSpan) : Option (Worker × Nat) :=
  let w := p.worker decl
  if sameName (metadataText text) p.completion decl ∧
      sameName (metadataText text) p.objectName info.protectedObject ∧
      sameName (metadataText text) p.operationName (info.routineAt w.target).specName ∧
      (p.sites.all (bindings text info declared)) ∧
      sameName (metadataText text) p.closing decl ∧ p.after ≠ 0
  then some (w, p.after) else none

def Grammar.readBody (g : Grammar) (text : Source) (start : Nat) (info : Metadata)
    (declared : List NameSpan) (decl : NameSpan) : Option (Worker × Nat) :=
  (g.parse text start).check text info declared decl

structure Bound (text : Source) (info : Metadata) (declared : List NameSpan) (w : Worker) : Prop where
  opened : sameName (metadataText text) w.completion w.declaration = true
  closed : sameName (metadataText text) w.closing w.declaration = true
  owner : sameName (metadataText text) w.objectName info.protectedObject = true
  operation : sameName (metadataText text) w.operationName (info.routineAt w.target).specName = true
  untimed : w.timing = {}
  role : (w.target = 1 ∧ w.scalar = {}) ∨
    (w.target = 2 ∧ BoundSites text info declared w.scalar)

theorem check_sound {p : Parsed} {text info declared decl w q}
    (h : p.check text info declared decl = some (w,q)) :
    w = p.worker decl ∧ q = p.after ∧ q ≠ 0 ∧ w.declaration = decl ∧ Bound text info declared w := by
  unfold Parsed.check at h
  dsimp only at h
  split at h
  · rename_i valid
    cases h
    obtain ⟨opened, owner, op, sites, closed, live⟩ := valid
    refine ⟨rfl, rfl, live, rfl, opened, closed, owner, op, rfl, ?_⟩
    unfold Parsed.worker
    cases present : p.sites with
    | none => exact .inl ⟨rfl,rfl⟩
    | some s =>
      rw [present] at sites
      exact .inr ⟨rfl, bindings_sound sites⟩
  · contradiction

def Grammar.readPair (g : Grammar) (text : Source) (start : Nat) (info : Metadata)
    (a b : NameSpan) : Option (List Worker) := do
  let (u,p) ← g.readBody text start info [a,b] a
  let (v,q) ← g.readBody text p info [a,b] b
  if u.target = v.target ∨ footer text q (unitName info) = false then none
  else some [u,v]

def Grammar.completions (g : Grammar) (text : Source) (start : Nat) (info : Metadata)
    (declared : List NameSpan) : List Worker :=
  match declared with
  | [a,b] =>
    if info.protectedRoutineCount = 3 ∧ info.routines.length = 4 ∧ info.completed = 4 ∧
        g.loopFreeBlock text (info.routineAt 4)
    then (g.readPair text start info a b).getD [] else []
  | _ => []

def completions := grammar.completions

structure Complete (text : Source) (start : Nat) (info : Metadata) (declared : List NameSpan)
    (ws : List Worker) : Prop where
  protectedCount : info.protectedRoutineCount = 3
  routineCount : info.routines.length = 4
  completed : info.completed = 4
  block : grammar.loopFreeBlock text (info.routineAt 4) = true
  two : ws.length = 2
  names : ws.map (·.declaration) = declared
  roles : ws.map (·.target) = [1,2] ∨ ws.map (·.target) = [2,1]
  bound : ∀ w ∈ ws, Bound text info declared w
  original : ∃ a b u v p q, declared = [a,b] ∧ ws = [u,v] ∧
    grammar.readBody text start info declared a = some (u,p) ∧
    grammar.readBody text p info declared b = some (v,q) ∧
    footer text q (unitName info) = true

private theorem pair_sound {text start} {info : Metadata} {a b ws}
    (header : info.protectedRoutineCount = 3 ∧ info.routines.length = 4 ∧ info.completed = 4 ∧
        grammar.loopFreeBlock text (info.routineAt 4))
    (read : grammar.readPair text start info a b = some ws) :
    Complete text start info [a,b] ws := by
  simp only [Grammar.readPair, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
  obtain ⟨⟨u,p⟩, first, ⟨v,q⟩, second, done⟩ := read
  split at done
  · contradiction
  rename_i endTest
  cases done
  obtain ⟨different, closed⟩ := not_or.mp endTest
  obtain ⟨_, _, _, nameU, left⟩ := check_sound first
  obtain ⟨_, _, _, nameV, right⟩ := check_sound second
  refine ⟨header.1, header.2.1, header.2.2.1, header.2.2.2, rfl, ?_, ?_, ?_,
    a,b,u,v,p,q,rfl,rfl,first,second,Bool.of_not_eq_false closed⟩
  · simp [nameU, nameV]
  · rcases left.role with ⟨x,_⟩ | ⟨x,_⟩ <;> rcases right.role with ⟨y,_⟩ | ⟨y,_⟩ <;>
      simp [x, y] at different ⊢
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl)
    · exact left
    · exact right

theorem completions_sound {text start info declared}
    (present : completions text start info declared ≠ []) :
    Complete text start info declared (completions text start info declared) := by
  rcases declared with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact (present rfl).elim
  · exact (present rfl).elim
  · simp only [completions, Grammar.completions] at present ⊢
    split at present
    · rename_i header
      rw [ite_eq_left header]
      cases read : grammar.readPair text start info a b with
      | none => simp [read] at present
      | some ws => exact pair_sound header read
    · contradiction
  · exact (present rfl).elim

end Silver.Packages.ProtectedObjects.StaticTasks.ScalarReader
