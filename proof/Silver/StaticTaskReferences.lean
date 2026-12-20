module

public import Silver.StaticTaskClaims
public import Silver.LocalInputPolicyDispatch
public meta import Silver.ProtectedToolLiterals

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Policy

namespace Reference

/-- The application arm with a protected object and live workers. The
caller has decoded the list and resolved entity names. The Uses field
of Reference_Scope is read only by the zero-worker arm. -/
inductive Origin | library | claim | ordinary | effects
  deriving DecidableEq

inductive Name | scopeOwner | target

def Name.read (owner target : Owner) : Name → Owner
  | .scopeOwner => owner
  | .target => target

inductive Token | effects | aorte | post
  deriving DecidableEq

def atom : Predicate → Token
  | .effects => .effects
  | .aorte => .aorte

inductive Need | always | atOrigin (o : Origin) | runtimePost (o : Origin)

def Need.test (origin : Origin) (hasPost : Bool) : Need → Bool
  | .always => true
  | .atOrigin o => decide (origin = o)
  | .runtimePost o => decide (origin = o) && hasPost

inductive Test | workerPresent | sets | everyReference

structure Program where
  claimScope : Origin
  effectsScope : Origin
  ordinaryScope : Origin
  restricted : Origin
  caller : Name
  callee : Name
  postAtom : Token
  effectsAtom : Token
  aorteAtom : Token
  effectsToken : Token
  postToken : Token
  fallback : Token
  rejectDuplicate : Bool
  required : Token → Need
  tests : List Test

def program : Program where
  claimScope := .claim
  effectsScope := .effects
  ordinaryScope := .ordinary
  restricted := .effects
  caller := .scopeOwner
  callee := .target
  postAtom := .post
  effectsAtom := .effects
  aorteAtom := .aorte
  effectsToken := .effects
  postToken := .post
  fallback := .aorte
  rejectDuplicate := true
  required
    | .effects => .always
    | .aorte => .atOrigin .ordinary
    | .post => .runtimePost .ordinary
  tests := [.workerPresent, .sets, .everyReference]

def Program.scope (p : Program) (role : Predicate) : Origin :=
  if role = .effects then p.effectsScope else p.ordinaryScope

/-- Reference_Policy checks all three spellings before Permitted_Reference.
Here none denotes a predicate outside the three recognized atoms. Only
the two assumption origins use the direct-target operand. -/
def Program.policy (p : Program) (origin : Origin) (target : Owner)
    (predicate : Option Token) (edge : Bool) : Bool :=
  let isPost := decide (predicate = some p.postAtom)
  let isEffects := decide (predicate = some p.effectsAtom)
  (isPost || isEffects || decide (predicate = some p.aorteAtom)) && !isPost &&
    match origin with
    | .claim => decide (target ≠ .other)
    | .ordinary | .effects => (decide (origin ≠ p.restricted) || isEffects) && edge
    | .library => false

theorem rejected (origin : Origin) (target : Owner) (edge : Bool) :
    program.policy origin target none edge = false ∧
    program.policy origin target (some .post) edge = false := ⟨rfl, rfl⟩

def Program.permitted (p : Program) (owns : Bool) (ws : List Reader.Worker)
    (claim c : Claim) : Bool :=
  p.policy (p.scope claim.role) c.owner (some (atom c.role))
    (direct owns ws (p.caller.read claim.owner c.owner) (p.callee.read claim.owner c.owner))

theorem permitted_iff (owns : Bool) (ws : List Reader.Worker) (claim c : Claim) :
    program.permitted owns ws claim c = true ↔
      direct owns ws claim.owner c.owner = true ∧ (claim.role = .effects → c.role = .effects) := by
  rcases claim with ⟨caller, role⟩
  rcases c with ⟨target, predicate⟩
  cases role <;> cases predicate <;>
    simp [Program.permitted, Program.policy, Program.scope, program, Name.read, atom]

/-- A list of marked cells represents the Boolean Assumption_Sets array.
The token column comes from Token_Kind, independently of Reference_Policy. -/
abbrev Key := Owner × Token
abbrev Bits := Bool × Bool × Bool

def Program.key (p : Program) (c : Claim) : Key :=
  (c.owner, if atom c.role = p.effectsAtom then p.effectsToken
    else if atom c.role = p.postAtom then p.postToken else p.fallback)

def row (seen : List Key) (target : Owner) : Bits :=
  (decide ((target, Token.effects) ∈ seen), decide ((target, Token.aorte) ∈ seen),
    decide ((target, Token.post) ∈ seen))

def emptyRow : Bits := (false, false, false)

def Program.expected (p : Program) (origin : Origin) (hasPost : Bool) : Bits :=
  ((p.required .effects).test origin hasPost, (p.required .aorte).test origin hasPost,
    (p.required .post).test origin hasPost)

def Program.complete (p : Program) (origin : Origin) (runtime : Owner → Bool)
    (seen : List Key) : Bool :=
  seen.all fun k => decide (row seen k.1 = emptyRow ∨
    row seen k.1 = p.expected origin (runtime k.1))

/-- Traversing the support checks the universal quantifier, including all
untouched rows. The array starts clear and Add_Assumption sets one bit. -/
theorem complete_all (p : Program) (origin : Origin) (runtime : Owner → Bool) (seen : List Key) :
    p.complete origin runtime seen = true ↔
      ∀ target, row seen target = emptyRow ∨ row seen target = p.expected origin (runtime target) := by
  rw [Program.complete, List.all_eq_true]
  constructor
  · intro checked target
    by_cases written : ∃ k ∈ seen, k.1 = target
    · obtain ⟨k, member, rfl⟩ := written
      exact of_decide_eq_true (checked k member)
    · have clear (token : Token) : (target, token) ∉ seen := fun h => written ⟨_, h, rfl⟩
      exact .inl (by simp [row, emptyRow, clear])
  · exact fun h k _ => decide_eq_true (h k.1)

def Program.setsFrom (p : Program) (origin : Origin) (runtime : Owner → Bool) :
    List Claim → List Key → Bool
  | [], seen => p.complete origin runtime seen
  | c :: cs, seen =>
    let k := p.key c
    (if p.rejectDuplicate then decide (k ∉ seen) else true) &&
      p.setsFrom origin runtime cs (k :: seen)

theorem key_eq (c : Claim) : program.key c = (c.owner, atom c.role) := by
  rcases c with ⟨_, role⟩
  cases role <;> rfl

private theorem marked (cs : List Claim) (o : Owner) (role : Predicate) :
    (o, atom role) ∈ cs.map program.key ↔ (⟨o, role⟩ : Claim) ∈ cs := by
  constructor
  · intro hit
    obtain ⟨⟨target, predicate⟩, mem, same⟩ := List.mem_map.mp hit
    rw [key_eq] at same
    cases predicate <;> cases role <;> cases same <;> exact mem
  · exact fun mem => List.mem_map.mpr ⟨⟨o, role⟩, mem, key_eq _⟩

private theorem fresh (cs : List Claim) (c : Claim) :
    program.key c ∉ cs.map program.key ↔ c ∉ cs := by
  rw [key_eq, marked]

/-- A failed duplicate test short-circuits before inserting the new cell.
The remaining test runs over the complete final table, in any order. -/
theorem setsFrom_iff (origin : Origin) (runtime : Owner → Bool) (cs past : List Claim) :
    program.setsFrom origin runtime cs (past.map program.key) = true ↔
      cs.Nodup ∧ (∀ c ∈ cs, c ∉ past) ∧
      program.complete origin runtime ((cs.reverse ++ past).map program.key) = true := by
  induction cs generalizing past with
  | nil => simp [Program.setsFrom]
  | cons c cs ih =>
    have step := ih (c :: past)
    rw [List.map_cons] at step
    change (decide (program.key c ∉ past.map program.key) &&
      program.setsFrom origin runtime cs (program.key c :: past.map program.key)) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_eq, fresh, step, List.reverse_cons,
      List.append_assoc, List.singleton_append, List.nodup_cons]
    simp only [List.mem_cons]
    grind

private theorem row_eq (cs : List Claim) (o : Owner) :
    row (cs.reverse.map program.key) o =
      (decide ((⟨o, .effects⟩ : Claim) ∈ cs), decide ((⟨o, .aorte⟩ : Claim) ∈ cs), false) := by
  have noPost : (o, Token.post) ∉ cs.reverse.map program.key := by
    intro hit
    obtain ⟨⟨_, role⟩, _, same⟩ := List.mem_map.mp hit
    rw [key_eq] at same
    cases role <;> cases same
  have effects := marked cs.reverse o .effects
  have aorte := marked cs.reverse o .aorte
  rw [List.mem_reverse] at effects aorte
  simp only [atom] at effects aorte
  simp only [row, effects, aorte, noPost, decide_false]

private theorem expected_eq (role : Predicate) :
    program.expected (program.scope role) false = (true, decide (role = .aorte), false) := by
  cases role <;> rfl

private theorem occupied (cs : List Claim) (c : Claim) (member : c ∈ cs) :
    row (cs.reverse.map program.key) c.owner ≠ emptyRow := by
  rw [row_eq]
  rcases c with ⟨o, role⟩
  cases role <;> simp [emptyRow, member]

private theorem exact_row (role : Predicate) (cs : List Claim) (target : Owner) :
    row (cs.reverse.map program.key) target = program.expected (program.scope role) false ↔
      (⟨target, .effects⟩ : Claim) ∈ cs ∧
      ((⟨target, .aorte⟩ : Claim) ∈ cs ↔ role = .aorte) := by
  rw [row_eq, expected_eq, Prod.mk.injEq, Prod.mk.injEq, decide_eq_true_eq]
  have same : decide ((⟨target, .aorte⟩ : Claim) ∈ cs) = decide (role = .aorte) ↔
      ((⟨target, .aorte⟩ : Claim) ∈ cs ↔ role = .aorte) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  rw [same]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, rfl⟩⟩

theorem final_sets (role : Predicate) (cs : List Claim) (runtime : Owner → Bool)
    (noPost : ∀ c ∈ cs, runtime c.owner = false) :
    program.complete (program.scope role) runtime (cs.reverse.map program.key) = true ↔
      ∀ c ∈ cs, (⟨c.owner, .effects⟩ : Claim) ∈ cs ∧
        ((⟨c.owner, .aorte⟩ : Claim) ∈ cs ↔ role = .aorte) := by
  rw [complete_all]
  constructor
  · intro ok c member
    have full := (ok c.owner).resolve_left (occupied cs c member)
    rw [noPost c member] at full
    exact (exact_row role cs c.owner).mp full
  · intro ok target
    by_cases written : ∃ c ∈ cs, c.owner = target
    · obtain ⟨c, member, rfl⟩ := written
      rw [noPost c member]
      exact .inr ((exact_row role cs c.owner).mpr (ok c member))
    · have clear (p : Predicate) : (⟨target, p⟩ : Claim) ∉ cs := fun h => written ⟨_, h, rfl⟩
      exact .inl (by rw [row_eq]; simp [clear, emptyRow])

def workerPresent (e : Entry) : Bool :=
  match e.claim.owner with
  | .worker _ => !e.premises.isEmpty
  | _ => true

theorem workerPresent_iff (e : Entry) :
    workerPresent e = true ↔ ∀ i, e.claim.owner = .worker i → e.premises ≠ [] := by
  rcases e with ⟨⟨owner, role⟩, cs⟩
  cases owner <;> simp [workerPresent]

def Test.run (p : Program) (runtime : Owner → Bool) (owns : Bool)
    (ws : List Reader.Worker) (e : Entry) : Test → Bool
  | .workerPresent => Reference.workerPresent e
  | .sets =>
    let o := p.scope e.claim.role
    if o = .ordinary ∨ o = .effects then p.setsFrom o runtime e.premises [] else true
  | .everyReference => e.premises.all (p.permitted owns ws e.claim)

def Program.run (p : Program) (runtime : Owner → Bool) (owns : Bool)
    (ws : List Reader.Worker) (e : Entry) : Bool :=
  p.tests.all (Test.run p runtime owns ws e)

private theorem protected_sets (runtime : Owner → Bool) (owns : Bool)
    (ws : List Reader.Worker) (e : Entry) :
    Test.run program runtime owns ws e .sets =
      program.setsFrom (program.scope e.claim.role) runtime e.premises [] := by
  rcases e with ⟨⟨_, role⟩, _⟩
  cases role <;> rfl

/-- Only action targets can pass Direct_Target. In particular, no
assumption about runtime postconditions on unresolved names is needed. -/
theorem run_iff (runtime : Owner → Bool) (action : ∀ i, runtime (.action i) = false)
    (owns : Bool) (ws : List Reader.Worker) (e : Entry) :
    program.run runtime owns ws e = true ↔ ReferenceChecks owns ws e := by
  have sets := setsFrom_iff (program.scope e.claim.role) runtime e.premises []
  have clear : ∀ c ∈ e.premises, c ∉ ([] : List Claim) := by simp
  rw [List.map_nil, List.append_nil, and_iff_right clear] at sets
  have allowed (c : Claim) (ok : direct owns ws e.claim.owner c.owner = true) :
      runtime c.owner = false := by
    generalize e.claim.owner = source at ok
    generalize c.owner = target at ok ⊢
    cases source <;> cases target <;> simp [direct] at ok
    exact action _
  change [Test.workerPresent, Test.sets, Test.everyReference].all
    (Test.run program runtime owns ws e) = true ↔ _
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, protected_sets, sets]
  change (workerPresent e = true ∧
    (e.premises.Nodup ∧ program.complete (program.scope e.claim.role) runtime
      (e.premises.reverse.map program.key) = true) ∧
    e.premises.all (program.permitted owns ws e.claim) = true) ↔ _
  simp only [workerPresent_iff, List.all_eq_true, permitted_iff]
  constructor
  · rintro ⟨present, ⟨unique, full⟩, legal⟩
    have cells := final_sets e.claim.role e.premises runtime (fun c h => allowed c (legal c h).1)
    exact ⟨present, unique, legal, cells.mp full⟩
  · intro ok
    have cells := final_sets e.claim.role e.premises runtime (fun c h => allowed c (ok.permitted c h).1)
    exact ⟨ok.present, ⟨ok.unique, cells.mpr ok.complete⟩, ok.permitted⟩

/-- In a one-target loop the new census follows from the independent
first-member, permission and final-row tests. It also applies to the
application projection of a timed caller. -/
theorem all_direct {owns ws e} (ok : ReferenceChecks owns ws e)
    (target : Owner) (edge : direct owns ws e.claim.owner target = true) :
    (⟨target, .effects⟩ : Claim) ∈ e.premises := by
  cases h : e.claim.owner with
  | worker i =>
    obtain ⟨c, member⟩ := List.exists_mem_of_ne_nil _ (ok.present i h)
    have permitted := (ok.permitted c member).1
    rw [h] at edge permitted
    have same : c.owner = target := by
      revert permitted
      generalize c.owner = name
      cases name <;> cases target <;> simp [direct] at edge ⊢
      grind
    rw [← same]
    exact (ok.complete c member).1
  | _ => rw [h] at edge; contradiction

end Reference

def decodedClaim (c : Claim) : Bool :=
  Reference.program.policy Reference.program.claimScope c.owner (some (Reference.atom c.role)) false

theorem decodedClaim_eq (c : Claim) : decodedClaim c = decide (c.owner ≠ .other) := by
  rcases c with ⟨_, role⟩
  cases role <;> rfl

def decodedReferences (owns : Bool) (ws : List Reader.Worker) (e : Entry) : Bool :=
  Reference.program.run (fun _ => false) owns ws e

theorem decodedReferences_eq (owns : Bool) (ws : List Reader.Worker) (e : Entry) :
    decodedReferences owns ws e = references owns ws e := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [references, decide_eq_true_eq]
  exact Reference.run_iff (fun _ => false) (fun _ => rfl) owns ws e

namespace Reference

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def Origin.render : Origin → List Char
  | .library => driver_chars% "Library_Reference"
  | .claim => driver_chars% "Application_Claim"
  | .ordinary => driver_chars% "Application_Assumption"
  | .effects => driver_chars% "Application_Effects_Assumption"

def Name.render : Name → List Char
  | .scopeOwner => driver_chars% "Scope.Owner"
  | .target => driver_chars% "Name"

def Token.spelling : Token → List Char
  | .effects => driver_chars% "Atom_CLAIM_EFFECTS"
  | .aorte => driver_chars% "Atom_CLAIM_AORTE"
  | .post => driver_chars% "Atom_CLAIM_POST"

def Token.column : Token → List Char
  | .effects => driver_chars% "Effects_Token"
  | .aorte => driver_chars% "AoRTE_Token"
  | .post => driver_chars% "Post_Token"

def Need.render : Need → List Char
  | .always => driver_chars% "True"
  | .atOrigin o => driver_chars% "Scope.Origin = " ++ o.render
  | .runtimePost o => driver_chars% "Scope.Origin = " ++ o.render ++
    driver_chars% " and then Has_Runtime_Postcondition (Target)"

def Program.renderScope (p : Program) : List Char :=
  driver_chars% r###"   function Claim_Scope (Kind : Audit_Kind) return Reference_Scope is
     (if Kind in Application_Audit | Reader_Body | Input_Libc_Interface then
        (Origin => "### ++
  p.claimScope.render ++
  driver_chars% r###", Job => Kind, Owner => Unknown, Uses => Names.No_Operations)
      else Library_Scope);

   function Assumption_Scope
     (Owner : Entity_Kind; Kind : Audit_Kind; Check : Main_Dependency_Check;
      Procedures : Procedure_Metadata; Context : Application_Context; Effects_Claim : Boolean) return Reference_Scope is
     (if Kind not in Application_Audit | Reader_Body | Input_Libc_Interface then Library_Scope
      else (Job => Kind, Origin => (if Effects_Claim then "### ++
  p.effectsScope.render ++
  driver_chars% r###" else "### ++
  p.ordinaryScope.render ++
  driver_chars% r###"),
            Owner => Owner,
            Uses => (if Owner /= Main_Entity then Caller_Uses (Owner, Procedures, Context)
                     elsif not Live_Main (Kind, Context) or else Check = Without_Main then Names.No_Operations
                     else (for Op in Names.Operation_Kind => Context.Owner_Direct_Uses (Op)
                             and then (Check /= Without_Acquisition or else Op /= Names.Argument_Call)
                             and then (Check /= Without_Rejection or else Op /= Names.Reject_Call)))));

   function Has_Runtime_Postcondition (Target : Entity_Kind) return Boolean is
     (Target in Put_Line | Put | First_Or_Default);

   function Permitted_Reference
     (Name : Entity_Kind; Scope : Reference_Scope; Is_Post, Is_Effects : Boolean;
      Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     ("### ++ Silver.LocalInput.Policy.Code.permissions ++
  driver_chars% r###"elsif Context.Workers.Count /= 0 then
        not Is_Post and then
          (case Scope.Origin is
             when "### ++
  Origin.claim.render ++
  driver_chars% r###" => Task_Owner (Name) /= Task_Reports.Other,
             when "### ++
  Origin.ordinary.render ++
  driver_chars% r###" | "### ++
  Origin.effects.render ++
  driver_chars% r###" =>
               (Scope.Origin /= "### ++
  p.restricted.render ++
  driver_chars% r###" or else Is_Effects)
               and then (Task_Reports.Direct_Target (Task_Owner ("### ++
  p.caller.render ++
  driver_chars% r###"), Task_Owner ("### ++
  p.callee.render ++
  driver_chars% r###"), Context)
                         or else (Time_Owner (Scope.Owner, Context)
                                  and then Name in Time_Entity)),
             when "### ++
  Origin.library.render ++
  driver_chars% r###" => False)"###

def Program.renderPolicy (p : Program) : List Char :=
  driver_chars% r###"   function Reference_Policy (Text : String; Entities, Reference : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope) return Boolean is
     (declare Predicate : constant Span := Field_Spec (Text, Reference, JSON_predicate);
              Is_Post : constant Boolean := String_Equal (Text, Predicate, "### ++
  p.postAtom.spelling ++
  driver_chars% r###");
              Is_Effects : constant Boolean := String_Equal (Text, Predicate, "### ++
  p.effectsAtom.spelling ++
  driver_chars% r###");
      begin (Is_Post or else Is_Effects or else String_Equal (Text, Predicate, "### ++
  p.aorteAtom.spelling ++
  driver_chars% r###"))
        and then Permitted_Reference
          (Reference_Target_Spec (Text, Entities, Reference, Source, Functions, Procedures, Context),
           Scope, Is_Post, Is_Effects, Functions, Procedures, Context));"###

def Program.renderSets (p : Program) : List Char :=
  driver_chars% r###"   function Protected_Assumptions
     (Kind : List_Kind; Scope : Reference_Scope; Context : Application_Context) return Boolean is
     (Kind = References and then
       (Context.Protected_Object /= Packages.No_Name or else Scope.Job in "### ++ Silver.LocalInput.Policy.Code.selected ++
  driver_chars% r###")
      and then Scope.Origin in "### ++
  Origin.ordinary.render ++
  driver_chars% r###" | "### ++
  Origin.effects.render ++
  driver_chars% r###");

   type Assumption_Kind is ("### ++
  Token.effects.column ++
  driver_chars% r###", "### ++
  Token.aorte.column ++
  driver_chars% r###", "### ++
  Token.post.column ++
  driver_chars% r###");
   type Predicate_Set is array (Assumption_Kind) of Boolean;
   type Assumption_Sets is array (Entity_Kind) of Predicate_Set;
   No_Predicates : constant Predicate_Set := (others => False);
   No_Assumptions : constant Assumption_Sets := (others => No_Predicates);

   --  Reference_Policy separately checks the spelling of all three tokens
   --  and the permission for each individual reference.
   function Token_Kind (Is_Effects, Is_Post : Boolean) return Assumption_Kind is
     (if Is_Effects then "### ++
  p.effectsToken.column ++
  driver_chars% r###" elsif Is_Post then "### ++
  p.postToken.column ++
  driver_chars% r###" else "### ++
  p.fallback.column ++
  driver_chars% r###");

   function Add_Assumption
     (Seen : Assumption_Sets; Target : Entity_Kind; Token : Assumption_Kind) return Assumption_Sets is
     (Seen with delta Target => (Seen (Target) with delta Token => True));

   --  Only the timed caller requires the five runtime operations.
   --  A scalar worker needs both predicates on all three callees.
   --  Merely checking the predicates on each surviving target would
   --  accept a report that dropped both references to one callee.
   function Complete_Assumptions
     (Seen : Assumption_Sets; Scope : Reference_Scope; Context : Application_Context) return Boolean is
     ("### ++ Silver.LocalInput.Policy.Code.assumptions ++
  driver_chars% r###"(not Time_Owner (Scope.Owner, Context) or else
         (Seen (Procedure_Entity_Base + 1) (Effects_Token)
          and then (for all T in Time_Entity => Seen (T) (Effects_Token))))
      and then (for all Target in Entity_Kind =>
        (if Task_Reports.Direct_Target (Task_Owner (Scope.Owner), Task_Owner (Target), Context) then
           Seen (Target) ("### ++
  p.effectsToken.column ++
  driver_chars% r###")))
      and then (for all Target in Entity_Kind =>
        Seen (Target) = No_Predicates or else
        Seen (Target) = ("### ++
  Token.effects.column ++
  driver_chars% r###" => "### ++
  (p.required .effects).render ++
  driver_chars% r###",
                         "### ++
  Token.aorte.column ++
  driver_chars% r###" => "### ++
  (p.required .aorte).render ++
  driver_chars% r###",
                         "### ++
  Token.post.column ++
  driver_chars% r###" => "### ++
  (p.required .post).render ++
  driver_chars% r###")));"###

def Program.renderSetsFrom (p : Program) : List Char :=
  driver_chars% r###"   function Assumption_Sets_From
     (Text : String; Items, Entities : Span; Position : Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope; Seen : Assumption_Sets) return Boolean is
     (declare M : constant Member := Item_Spec (Text, Items, Position);
      begin
        (case M.State is
           when Broken => False,
           when Finished => Complete_Assumptions (Seen, Scope, Context),
           when Present =>
             (declare Target : constant Entity_Kind :=
                        Reference_Target_Spec (Text, Entities, M.Value, Source, Functions, Procedures, Context);
                      Predicate : constant Span := Field_Spec (Text, M.Value, JSON_predicate);
                      Token : constant Assumption_Kind := Token_Kind
                        (String_Equal (Text, Predicate, "### ++
  p.effectsAtom.spelling ++
  driver_chars% r###"),
                         String_Equal (Text, Predicate, "### ++
  p.postAtom.spelling ++
  driver_chars% r###"));
              begin "### ++
  (if p.rejectDuplicate then driver_chars% r###"not Seen (Target) (Token)
                and then "### else []) ++
  driver_chars% r###"Assumption_Sets_From
                  (Text, Items, Entities, M.Next, Source, Functions, Procedures, Context,
                   Scope, Add_Assumption (Seen, Target, Token)))));"###

def Test.render : Test → List Char
  | .workerPresent => driver_chars% r###"
        and then (if Kind = References and then Scope.Owner in Worker_Entity then
          Item_Spec (Text, Items, Items.First + 1).State = Present)"###
  | .sets => driver_chars% r###"
        and then (if Protected_Assumptions (Kind, Scope, Context) then Assumption_Sets_From
          (Text, Items, Entities, Items.First + 1, Source, Functions, Procedures, Context, Scope, No_Assumptions))"###
  | .everyReference => driver_chars% r###"
        and then List_Policy (List_From (Text, Items, Entities, Kind, Items.First + 1, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope), Kind));"###

def Program.renderList (p : Program) : List Char :=
  driver_chars% r###"   function List_Spec
     (Text : String; Items, Entities : Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope) return Boolean is
     (Valid (Text, Items) and then Text (Items.First) = '['
        and then Text (Items.Last) = ']'"### ++
  (p.tests.map Test.render).flatten

end Reference

def referenceScopeCode : List Char := Reference.program.renderScope
def referencePolicyCode : List Char := Reference.program.renderPolicy
def assumptionSetsCode : List Char := Reference.program.renderSets
def assumptionSetsFromCode : List Char := Reference.program.renderSetsFrom
def referenceListCode : List Char := Reference.program.renderList

end Silver.Packages.ProtectedObjects.StaticTasks.Policy
