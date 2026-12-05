module

public import Silver.ScalarExecutableStatementBounds
public import Silver.ScalarControlApplicationSourceTrace

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Compose Predicate Initializers Packages ApplicationPackages ControlBlocks ControlNative
open SourceTree (Node)
open Ordinary (OriginalBody Scope)

/-- Each node of the physical decoder contributes the original operand
readings of that node and the contexts of its actual recursive calls. -/
private def NodeSites {Key : Type} (P : Key → Block → Prop) (site : Key) : Node Key → Prop
  | .leaf code => P site code
  | .follow next => ∀ code, P next code → P site code
  | .sequence head tail => ∀ a b, P head a → P tail b → P site (a.append b)
  | .conditional g yes no => ∀ a b, P yes a → P no b → P site (.conditional g a b .empty)
  | .iteration inner index h child => ∀ body, P child body → P site (.iteration inner index h body .empty)

private theorem treeSites {Key : Type} {step : Key → Option (Node Key)} {P : Key → Block → Prop}
    (one : ∀ key node, step key = some node → NodeSites P key node) {key code} (trace : SourceTree.Trace step key code) :
    P key code := by
  obtain ⟨fuel, chosen⟩ := trace
  induction fuel generalizing key code with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨node, read, next⟩ := Option.bind_eq_some_iff.mp chosen
    have here := one key node read
    cases node with
    | leaf entry => cases Option.some.inj next; exact here
    | follow child => exact here _ (ih next)
    | sequence head tail | conditional guard head tail =>
      obtain ⟨a, first, more⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨b, last, rfl⟩ := Option.map_eq_some_iff.mp more
      exact here a b (ih first) (ih last)
    | iteration inner index header child =>
      obtain ⟨b, body, rfl⟩ := Option.map_eq_some_iff.mp next
      exact here b (ih body)

private theorem basicSites {file : OriginalFile} {s : BasicStatement.Site file} {code}
    (lengths : s.sources.lengths [] s.ctx.model = initializerLengths file.prefixBytes s.ctx.model)
    (read : s.block = some code) : BlockSites file s.ctx.model code := by
  classical
  unfold BasicStatement.Site.block at read
  split at read
  · obtain ⟨⟨id, p⟩, selected, rfl⟩ := Option.map_eq_some_iff.mp read
    exact ⟨procedureSites lengths selected, trivial⟩
  · split at read
    · rename_i found
      cases Option.some.inj read
      have canonical := found.choose_spec
      change Statements.StepAt file s.ctx.model s.catalog s.text.static (s.sources.lengths [] s.ctx.model) _ _ _ at canonical
      rw [lengths] at canonical
      exact ⟨statementSites canonical, trivial⟩
    · contradiction

abbrev PhysicalLengths {file} (p : OriginalBody file) :=
  ∀ ctx, p.sources.lengths [] ctx = initializerLengths file.prefixBytes ctx

private def AtScope {file} (p : OriginalBody file) (scope : Ordinary.Scope) (code : Block) : Prop :=
  (p.native scope).model = scope.ctx → BlockSites file scope.ctx code

private theorem leafAt {file} {p : OriginalBody file} (physical : PhysicalLengths p) {scope before code}
    (read : (p.site scope before).block = some code) : AtScope p scope code := by
  intro model
  exact model ▸ basicSites (physical _) read

private theorem guardAt {file} {p : OriginalBody file} (physical : PhysicalLengths p) {scope : Ordinary.Scope} {before arm}
    (chosen : Control.reached file scope.ctx scope.catalog scope.ctx.flow (p.sources.bodies scope.catalog)
      (p.sources.lengths [] scope.ctx) before = some arm) :
    ExpressionSites file scope.ctx (arm.condition.original.input ExpressionActual.boolean).value := by
  rw [physical] at chosen
  exact guardSites chosen

private theorem loopAt {file} {p : OriginalBody file} (physical : PhysicalLengths p) {scope before r header body}
    (read : (p.loopSite scope before).header = some header) (inside : AtScope p (p.innerScope scope before r) body) :
    AtScope p scope (.iteration ((p.loopSite scope before).inner r) (scope.ctx.scalarNames.length + 1) header body .empty) := by
  intro model
  exact ⟨⟨rfl, (fun closed => ⟨closed.pure, closed.noArguments, closed.noNames⟩), rfl⟩,
    loopSites (physical _) read, inside (p.loop_model model _), trivial⟩

private theorem ordinaryGuard {file} {p : OriginalBody file} (physical : PhysicalLengths p) {calls scope before word} {key : Ordinary.Invocation} {node}
    (same : key.scope = scope)
    (chosen : Ordinary.guardNode p calls scope before word = some node) :
    NodeSites (fun (site : Ordinary.Invocation) => AtScope p site.scope) key node := by
  obtain ⟨arm, hit, done⟩ := Option.bind_eq_some_iff.mp chosen
  cases Option.some.inj done
  intro yes no left right
  rw [same]
  exact fun model => ⟨guardAt physical hit, left model, right model, trivial⟩

private theorem ordinaryNode {file} (p : OriginalBody file) (physical : PhysicalLengths p) (key : Ordinary.Invocation) (node)
    (selected : Ordinary.sourceStep p key = some node) :
    NodeSites (fun (site : Ordinary.Invocation) => AtScope p site.scope) key node := by
  rcases key with ⟨routine, scope, before⟩
  cases routine <;> simp only [Ordinary.sourceStep, Ordinary.stepWith] at selected
  case statement =>
    split at selected
    · contradiction
    split at selected
    · cases Option.some.inj selected; exact fun _ x => x
    split at selected
    · cases Option.some.inj selected; exact fun _ x => x
    · obtain ⟨block, chosen, rfl⟩ := Option.map_eq_some_iff.mp selected
      exact leafAt physical chosen
  case conditional =>
    split at selected
    · contradiction
    · exact ordinaryGuard physical rfl selected
  case alternative =>
    split at selected
    · contradiction
    split at selected
    · exact ordinaryGuard physical rfl selected
    split at selected
    · cases Option.some.inj selected; exact fun _ x => x
    split at selected
    · cases Option.some.inj selected; exact fun _ => trivial
    · contradiction
  case loopBody =>
    obtain ⟨r, _, tail⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨h, read, done⟩ := Option.bind_eq_some_iff.mp tail
    try dsimp only at done
    split at done
    · contradiction
    · cases Option.some.inj done
      exact fun _ body => loopAt physical read body
  case read stop =>
    split at selected
    · contradiction
    · cases Option.some.inj selected
      exact fun _ _ head tail model => (head model).append (tail model)
  case tail stop => cases Option.some.inj selected; exact fun _ x => x
  case tailModel stop =>
    split at selected
    · contradiction
    split at selected
    · cases Option.some.inj selected; exact fun _ => trivial
    split at selected
    · contradiction
    · cases Option.some.inj selected
      exact fun _ _ head tail model => (head model).append (tail model)

theorem ordinaryBodySites {file} {p : OriginalBody file} {scope before stop required code} (physical : PhysicalLengths p)
    (model : (p.native scope).model = scope.ctx) (trace : Ordinary.SourceTrace p scope before stop required code) :
    BlockSites file scope.ctx code := (treeSites (ordinaryNode p physical) trace) model

private def applicationScope : Application.SourceSite → Ordinary.Scope
  | .range scope .. | .statement scope _ | .arms scope _ | .alternative scope _ => scope

private theorem applicationNode {file} (p : OriginalBody file) (physical : PhysicalLengths p) (key : Application.SourceSite) (node)
    (selected : Application.sourceStep p key = some node) :
    NodeSites (fun site => AtScope p (applicationScope site)) key node := by
  cases key with
  | range scope before stop =>
    simp only [Application.sourceStep, Application.sourceRange] at selected
    split at selected
    · cases Option.some.inj selected; exact fun _ => trivial
    · try dsimp only at selected
      split at selected
      · cases Option.some.inj selected
        exact fun _ _ head tail model => (head model).append (tail model)
      · contradiction
  | statement scope before =>
    simp only [Application.sourceStep, Application.sourceStatement] at selected
    split at selected
    · contradiction
    · obtain ⟨code, read, rfl⟩ := Option.map_eq_some_iff.mp selected
      exact leafAt physical read
    · try dsimp only at selected
      obtain ⟨r, _, tail⟩ := Option.bind_eq_some_iff.mp selected
      obtain ⟨h, read, done⟩ := Option.bind_eq_some_iff.mp tail
      try dsimp only at done
      split at done
      · contradiction
      · cases Option.some.inj done
        exact fun _ body => loopAt physical read body
    · try dsimp only at selected
      obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp selected
      obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp more
      split at done
      · contradiction
      · cases Option.some.inj done; exact fun _ x => x
  | arms scope args =>
    simp only [Application.sourceStep, Application.sourceArms] at selected
    try dsimp only at selected
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨g, guard, done⟩ := Option.bind_eq_some_iff.mp tail
    try dsimp only at done
    split at done
    · contradiction
    · cases Option.some.inj done
      exact fun _ _ yes no model => ⟨guardAt physical guard, yes model, no model, trivial⟩
    · cases Option.some.inj done
      exact fun _ _ yes no model => ⟨guardAt physical guard, yes model, no model, trivial⟩
  | alternative scope args =>
    simp only [Application.sourceStep, Application.sourceAlternative] at selected
    try dsimp only at selected
    split at selected
    · cases Option.some.inj selected; exact fun _ => trivial
    · cases Option.some.inj selected; exact fun _ x => x

theorem applicationBodySites {file} {p : OriginalBody file} {scope before after code} (physical : PhysicalLengths p)
    (model : (p.native scope).model = scope.ctx) (trace : Application.SourceTrace p scope before after code) :
    BlockSites file scope.ctx code := (treeSites (applicationNode p physical) trace) model

end Silver.ScalarFunctions.Occurrence.Mixed.Executable
