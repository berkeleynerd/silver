module

public import Silver.ScalarExecutableBodySource
public import Silver.ScalarControlApplicationFullSourceTrace
public import Silver.ProtectedExecutableOperands

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Compose Predicate Initializers Packages ApplicationPackages ControlBlocks ControlNative
open SourceTree (Node)
open Ordinary (OriginalBody Scope)

/-- Each node of the physical decoder contributes the original operand
readings of that node and the contexts of its actual recursive calls. -/
private def FullNodeSites {Key : Type} (P : Key → Block → Prop) (site : Key) : Node Key → Prop
  | .leaf code => P site code
  | .follow next => ∀ code, P next code → P site code
  | .sequence head tail => ∀ a b, P head a → P tail b → P site (a.append b)
  | .conditional g yes no => ∀ a b, P yes a → P no b → P site (.conditional g a b .empty)
  | .iteration inner index h child => ∀ body, P child body → P site (.iteration inner index h body .empty)

private theorem fullTreeSites {Key : Type} {step : Key → Option (Node Key)} {P : Key → Block → Prop}
    (one : ∀ key node, step key = some node → FullNodeSites P key node) {key code} (trace : SourceTree.Trace step key code) :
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

private theorem fallbackSites {file : OriginalFile} {s : BasicStatement.Site file} {code}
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

/-- Every successful complete basic decode retains its actual operand
sites. Branch selection is taken from the decoder itself; the syntax result
does not require a semantic acceptance certificate. -/
private theorem fullBasicSites {file : OriginalFile} {s : BasicStatement.Site file} {code}
    (lengths : s.sources.lengths [] s.ctx.model = initializerLengths file.prefixBytes s.ctx.model)
    (read : ProtectedObjects.ApplicationBasic.block s = some code) : BlockSites file s.ctx.model code := by
  classical
  unfold ProtectedObjects.ApplicationBasic.block at read
  dsimp only at read
  split at read
  · split at read
    · split at read
      · split at read
        · obtain ⟨call, source, rfl⟩ := Option.map_eq_some_iff.mp read
          have chosen := (ProtectedObjects.Getter.read_iff (mask := NativeInput.ordinary.mask)
            (ProtectedObjects.ApplicationBasic.rhs_bounded s)).mp source
          exact ⟨ProtectedObjects.ApplicationBasic.getterExpressionSites chosen lengths, trivial⟩
        · exact fallbackSites lengths read
      · exact fallbackSites lengths read
    · split at read
      · split at read
        · exact fallbackSites lengths read
        · split at read
          · obtain ⟨⟨id, payload⟩, selected, rfl⟩ := Option.map_eq_some_iff.mp read
            exact ⟨procedureSites lengths selected, trivial⟩
          · exact fallbackSites lengths read
      · exact fallbackSites lengths read
  · exact fallbackSites lengths read

private def FullAtScope {file} (p : OriginalBody file) (scope : Ordinary.Scope) (code : Block) : Prop :=
  (p.native scope).model = scope.ctx → BlockSites file scope.ctx code

private theorem fullLeafAt {file} {p : OriginalBody file} (physical : PhysicalLengths p) {scope before code}
    (read : ProtectedObjects.ApplicationBasic.block (p.site scope before) = some code) : FullAtScope p scope code := by
  intro model
  exact model ▸ fullBasicSites (physical _) read

private theorem fullGuardAt {file} {p : OriginalBody file} (physical : PhysicalLengths p) {scope : Ordinary.Scope} {before arm}
    (chosen : Control.reached file scope.ctx scope.catalog scope.ctx.flow (p.sources.bodies scope.catalog)
      (p.sources.lengths [] scope.ctx) before = some arm) :
    ExpressionSites file scope.ctx (arm.condition.original.input ExpressionActual.boolean).value := by
  rw [physical] at chosen
  exact guardSites chosen

private theorem fullLoopAt {file} {p : OriginalBody file} (physical : PhysicalLengths p) {scope before r header body}
    (read : (p.loopSite scope before).header = some header) (inside : FullAtScope p (p.innerScope scope before r) body) :
    FullAtScope p scope (.iteration ((p.loopSite scope before).inner r) (scope.ctx.scalarNames.length + 1) header body .empty) := by
  intro model
  exact ⟨⟨rfl, (fun closed => ⟨closed.pure, closed.noArguments, closed.noNames⟩), rfl⟩,
    loopSites (physical _) read, inside (p.loop_model model _), trivial⟩

private def fullApplicationScope : Application.SourceSite → Ordinary.Scope
  | .range scope .. | .statement scope _ | .arms scope _ | .alternative scope _ => scope

private theorem fullApplicationNode {file} (p : OriginalBody file) (physical : PhysicalLengths p) (key : Application.SourceSite) (node)
    (selected : Application.fullSourceStep p key = some node) :
    FullNodeSites (fun site => FullAtScope p (fullApplicationScope site)) key node := by
  cases key with
  | range scope before stop =>
    simp only [Application.fullSourceStep, Application.fullSourceRange] at selected
    split at selected
    · cases Option.some.inj selected; exact fun _ => trivial
    · try dsimp only at selected
      split at selected
      · cases Option.some.inj selected
        exact fun _ _ head tail model => (head model).append (tail model)
      · contradiction
  | statement scope before =>
    simp only [Application.fullSourceStep, Application.fullSourceStatement] at selected
    split at selected
    · contradiction
    · obtain ⟨code, read, rfl⟩ := Option.map_eq_some_iff.mp selected
      exact fullLeafAt physical read
    · try dsimp only at selected
      obtain ⟨r, _, tail⟩ := Option.bind_eq_some_iff.mp selected
      obtain ⟨h, read, done⟩ := Option.bind_eq_some_iff.mp tail
      try dsimp only at done
      split at done
      · contradiction
      · cases Option.some.inj done
        exact fun _ body => fullLoopAt physical read body
    · try dsimp only at selected
      obtain ⟨_, _, more⟩ := Option.bind_eq_some_iff.mp selected
      obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp more
      split at done
      · contradiction
      · cases Option.some.inj done; exact fun _ x => x
  | arms scope args =>
    simp only [Application.fullSourceStep, Application.fullSourceArms] at selected
    try dsimp only at selected
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨g, guard, done⟩ := Option.bind_eq_some_iff.mp tail
    try dsimp only at done
    split at done
    · contradiction
    · cases Option.some.inj done
      exact fun _ _ yes no model => ⟨fullGuardAt physical guard, yes model, no model, trivial⟩
    · cases Option.some.inj done
      exact fun _ _ yes no model => ⟨fullGuardAt physical guard, yes model, no model, trivial⟩
  | alternative scope args =>
    simp only [Application.fullSourceStep, Application.fullSourceAlternative] at selected
    try dsimp only at selected
    split at selected
    · cases Option.some.inj selected; exact fun _ => trivial
    · cases Option.some.inj selected; exact fun _ x => x

/-- The complete application trace supplies the original String and nested
Boolean sites of the identical decoded block, including both branches and
all recursive loop bodies. -/
theorem fullApplicationBodySites {file} {p : OriginalBody file} {scope before after code} (physical : PhysicalLengths p)
    (model : (p.native scope).model = scope.ctx) (trace : Application.FullSourceTrace p scope before after code) :
    BlockSites file scope.ctx code := (fullTreeSites (fullApplicationNode p physical) trace) model

end Silver.ScalarFunctions.Occurrence.Mixed.Executable
