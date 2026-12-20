module

public import Silver.LocalInputSourceStep

@[expose] public section

namespace Silver.LocalInput.Scanner

set_option maxHeartbeats 450000

/-- A saved level takes the current body, a possible false arm, and the
continuation outside the construct. This distinguishes a sequence after
the entire conditional from a sequence inside its last alternative. -/
abbrev Wrap := Block → Block → Block → Block

structure Builder where
  ds : List Declaration := []
  outer : List Wrap := []
  current : Block → Block := id

def Builder.body (b : Builder) := b.current .done
def Builder.result (b : Builder) : Program := ⟨b.ds, b.body⟩
def Builder.saved (b : Builder) := b.outer.headD (fun _ _ k => k)

def Builder.append (b : Builder) (f : Block → Block) : Builder :=
  {b with current := fun k => b.current (f k)}

def Builder.openBlock (b : Builder) (w : Wrap) : Builder :=
  ⟨b.ds, w :: b.outer, id⟩

def Builder.replace (b : Builder) (w : Wrap) : Builder :=
  ⟨b.ds, w :: b.outer.tail, id⟩

def Builder.advance (b : Builder) : Action → Builder
  | .invalid | .start | .finish => b
  | .object n v => {b with ds := b.ds ++ [⟨n.first, v⟩]}
  | .branch g => b.openBlock (fun yes no k => b.current (.choice g yes no k))
  | .loop n l u => b.openBlock (fun body _ k => b.current (.loop n.first l u body k))
  | .more g => b.replace (fun yes no k => b.saved b.body (.choice g yes no .done) k)
  | .otherwise => b.replace (fun body _ k => b.saved b.body body k)
  | .close => ⟨b.ds, b.outer.tail, b.saved b.body .done⟩
  | .read a i j => b.append (.read a i j)
  | .skip => b.append Block.skip
  | .output bytes => b.append (.putLine bytes)
  | .assign i v => b.append (.assign i v)

structure Declared (fs : Frames) (ds : List Declaration) : Prop where
  initialized : DeclarationsValid emptyScope ds
  eq : declarationsScope emptyScope ds = scope fs

theorem add_object (s : Scope) (ds : List Declaration) (d : Declaration)
    (previous : DeclarationsValid s ds) (unused : declarationsScope s ds d.id = none)
    (good : d.initial.Valid) :
    DeclarationsValid s (ds ++ [d]) ∧
    declarationsScope s (ds ++ [d]) = bind (declarationsScope s ds) d.id d.initial.kind := by
  induction ds generalizing s with
  | nil => exact ⟨⟨unused, good, trivial⟩, rfl⟩
  | cons a ds ih =>
    have next := ih (bind s a.id a.initial.kind) previous.2.2 unused
    exact ⟨⟨previous.1, previous.2.1, next.1⟩, next.2⟩

theorem Declared.push {fs : Frames} {ds : List Declaration} (h : Declared fs ds)
    (n : Span) (v : Value) (p : Nat) (unused : scope fs n.first = none) (valid : v.Valid) :
    Declared (.binding v.kind n p :: fs) (ds ++ [⟨n.first, v⟩]) := by
  have next := add_object emptyScope ds ⟨n.first, v⟩ h.initialized (by rw [h.eq]; exact unused) valid
  exact ⟨next.1, by rw [next.2, h.eq]; rfl⟩

/-- A partially built tree remains valid for every well-typed completion.
An open then arm additionally permits a nonempty false branch. A loop or
an else arm is closed with no further alternative. -/
inductive Filled (ds : List Declaration) :
    Frames → List Wrap → Block → Bool → Bool → Prop
  | main {fs p body r o} (declared : Declared fs ds)
      (valid : Block.Valid (scope fs) body) (reads : body.reads = r) (outputs : body.outputs = o) :
      Filled ds (.marker .main p :: fs) [] body r o
  | branch {fs p} {w : Wrap} {ws body r o}
      (join : ∀ no k : Block, no.Valid (scope fs) → k.Valid (scope fs) →
        Filled ds fs ws (w body no k) (r || no.reads || k.reads) (o || no.outputs || k.outputs)) :
      Filled ds (.marker .thenArm p :: fs) (w :: ws) body r o
  | nested {fs frame} {w : Wrap} {ws body r o}
      (kind : top (frame :: fs) = .elseArm ∨ top (frame :: fs) = .loopBody)
      (join : ∀ k : Block, k.Valid (scope fs) →
        Filled ds fs ws (w body .done k) (r || k.reads) (o || k.outputs)) :
      Filled ds (frame :: fs) (w :: ws) body r o

def Building (fs : Frames) (r o : Bool) (b : Builder) : Prop :=
  ∀ k : Block, k.Valid (scope fs) →
    Filled b.ds fs b.outer (b.current k) (r || k.reads) (o || k.outputs)

theorem Building.full {fs : Frames} {r o : Bool} {b : Builder} (h : Building fs r o b) :
    Filled b.ds fs b.outer b.body r o := by
  simpa only [Builder.body, Block.reads, Block.outputs, Bool.or_false] using h .done trivial

theorem Building.phase {fs : Frames} {r o : Bool} {b : Builder} (h : Building fs r o b) :
    top fs ≠ .declarations := by
  rcases b with ⟨ds, ws, f⟩
  have full : Filled ds fs ws (f .done) r o := h.full
  cases full with
  | main | branch => intro e; contradiction
  | nested kind _ => rcases kind with l | r <;> simp [*]

theorem Building.choice {fs : Frames} {r o : Bool} {b : Builder} (h : Building fs r o b)
    (p : Nat) (g : Condition) (guard : g.Valid (scope fs)) :
    Building (.marker .thenArm p :: fs) r o (b.advance (.branch g)) := by
  intro yes ok
  apply Filled.branch
  intro no k alternative rest
  have joined := h (.choice g yes no k) ⟨guard, ok, alternative, rest⟩
  simp only [Block.reads, Block.outputs, Bool.or_assoc] at joined ⊢
  exact joined

theorem Building.loop {fs : Frames} {r o : Bool} {b : Builder} (h : Building fs r o b)
    (p : Nat) (n : Span) (l u : Nat) (unused : scope fs n.first = none)
    (low : l ≤ maxSourceLength) (high : u ≤ maxSourceLength) :
    Building (.binding .index n p :: fs) r o (b.advance (.loop n l u)) := by
  intro body ok
  apply Filled.nested (.inr rfl)
  intro k rest
  have joined := h (.loop n.first l u body k) ⟨unused, low, high, ok, rest⟩
  simp only [Block.reads, Block.outputs, Bool.or_assoc] at joined ⊢
  exact joined

theorem Building.more {fs : Frames} {r o : Bool} {b : Builder} (h : Building fs r o b)
    (arm : top fs = .thenArm) (g : Condition) (guard : g.Valid (scope fs)) :
    Building fs r o (b.advance (.more g)) := by
  rcases b with ⟨ds, ws, f⟩
  have full : Filled ds fs ws (f .done) r o := h.full
  cases full with
  | main => contradiction
  | nested kind _ => rw [arm] at kind; simp at kind
  | branch join =>
    intro yes ok
    apply Filled.branch
    intro no k alternative rest
    have joined := join (.choice g yes no .done) k ⟨guard, ok, alternative, trivial⟩ rest
    simp only [Block.reads, Block.outputs, Bool.or_false, Bool.or_assoc] at joined ⊢
    exact joined

theorem Building.otherwise {fs : Frames} {r o : Bool} {b : Builder} (h : Building fs r o b)
    (arm : top fs = .thenArm) (p : Nat) :
    Building (.marker .elseArm p :: fs.tail) r o (b.advance .otherwise) := by
  rcases b with ⟨ds, ws, f⟩
  have full : Filled ds fs ws (f .done) r o := h.full
  cases full with
  | main => contradiction
  | nested kind _ => rw [arm] at kind; simp at kind
  | branch join =>
    intro body ok
    apply Filled.nested (.inl rfl)
    intro k rest
    exact join body k ok rest

theorem Building.close {fs : Frames} {r o : Bool} {b : Builder} (h : Building fs r o b)
    (nested : top fs = .thenArm ∨ top fs = .elseArm ∨ top fs = .loopBody) :
    Building fs.tail r o (b.advance .close) := by
  rcases b with ⟨ds, ws, f⟩
  have full : Filled ds fs ws (f .done) r o := h.full
  cases full with
  | main => simp [top] at nested
  | nested _ join => exact join
  | branch join =>
    intro k rest
    have closed := join .done k trivial rest
    simp only [Block.reads, Block.outputs, Bool.or_false] at closed
    exact closed

theorem Building.finish {fs : Frames} {o : Bool} {b : Builder} (h : Building fs true o b)
    (main : top fs = .main) : b.result.Valid ∧ b.result.body.outputs = o := by
  rcases b with ⟨ds, ws, f⟩
  have full : Filled ds fs ws (f .done) true o := h.full
  cases full with
  | branch => contradiction
  | nested kind _ => rw [main] at kind; simp at kind
  | main declared valid reads outputs =>
    refine ⟨⟨declared.initialized, ?_, reads⟩, outputs⟩
    change (f .done).Valid (declarationsScope emptyScope ds)
    rw [declared.eq]
    exact valid

theorem Building.read {fs : Frames} {r o : Bool} {b : Builder} (h : Building fs r o b)
    (a i j : Nat) (targets : Targets (scope fs) a i j) :
    Building fs true o (b.advance (.read a i j)) := by
  intro k rest
  have joined := h (.read a i j k) ⟨targets, rest⟩
  simp only [Block.reads, Block.outputs, Bool.or_true, Bool.true_or] at joined ⊢
  exact joined

theorem Building.output {fs : Frames} {r o : Bool} {b : Builder} (h : Building fs r o b)
    (bytes : Source) (valid : (Sequence.Effect.output bytes).Valid) :
    Building fs r true (b.advance (.output bytes)) := by
  intro k rest
  have joined := h (.putLine bytes k) ⟨valid, rest⟩
  simp only [Block.reads, Block.outputs, Bool.or_true, Bool.true_or] at joined ⊢
  exact joined

theorem Building.skip {fs : Frames} {r o : Bool} {b : Builder} (h : Building fs r o b) :
    Building fs r o (b.advance .skip) := by
  intro k rest
  exact h (.skip k) rest

theorem Building.assign {fs : Frames} {r o : Bool} {b : Builder} (h : Building fs r o b)
    (i : Nat) (v : Bool) (flag : scope fs i = some .flag) :
    Building fs r o (b.advance (.assign i v)) := by
  intro k rest
  exact h (.assign i v k) ⟨flag, rest⟩

end Silver.LocalInput.Scanner
