module

public import Silver.ScalarControlLoopFrame
public import Silver.PredicateLoopFlowValidity
public import Silver.PredicateBodyFlowValidity
public import Silver.PredicateNativeState

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Loop
open Compose Predicate ApplicationPackages

/-- Array and Range headers inherit native bounds from their metadata. Only
the counted branch needs the two physical operand-return facts. -/
theorem Selected.bounds_bounded {file : OriginalFile} {s : Site file} {h r}
    (selected : Selected s h r) (arrays : s.ctx.ArraysReady file.prefixBytes)
    (counted : loopIsArray file.prefixBytes s.before.scan = false →
      (loopRange file.prefixBytes s.ctx s.before.scan).after = 0 →
      s.pair.low.bounds.Bounded ∧ s.pair.high.bounds.Bounded) : r.bounds.Bounded := by
  cases selected with
  | array _ _ =>
    exact (ArrayBindings.binding_components_valid
      (fun entry found => (arrays.member_valid found).2.1.1)
      (loopArrayTarget file.prefixBytes s.ctx s.before.scan)).1
  | range _ present _ => exact (loopRange_safe arrays present).1
  | counted form noRange _ =>
    exact Integer.loopBounds_bounded (counted form noRange).1 (counted form noRange).2

/-- A loop copies every native context field and adds its immutable binder. -/
def Site.nativeInner {file} (s : Site file) (c : Predicate.Native.Context) (r : Result) :
    Predicate.Native.Context := {c with scalarNames := s.ctx.scalarNames ++ [s.row r.bounds]}

theorem Site.nativeInner_model {file} (s : Site file) (c : Predicate.Native.Context) (r : Result)
    (same : c.model = s.ctx) : (s.nativeInner c r).model = s.inner r := by
  change {c.model with scalarNames := s.ctx.scalarNames ++ [s.row r.bounds]} = _
  rw [same]
  rfl

theorem binder_valid {file : OriginalFile} {s : Site file} {scanner}
    (allowed : s.allowed scanner = true) :
    0 < s.binder.first ∧ s.binder.first < s.binder.after ∧ s.binder.after ≤ file.prefixBytes.length + 1 := by
  have named : s.binder.first ≠ 0 ∧ s.binder.first < s.binder.after :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).1).1).1
  exact ⟨Nat.pos_of_ne_zero named.1, named.2, Expressions.model_name_valid ..⟩

/-- The header guards establish the name and capacity facts for the new
binding. Native interval typing supplies both endpoints, including empty ranges. -/
theorem Site.inner_valid {file : OriginalFile} {s : Site file} {c : Predicate.Native.Context} {r scanner}
    (same : c.model = s.ctx) (valid : Predicate.Native.ValidContext file.prefixBytes c)
    (allowed : s.allowed scanner = true) (typed : r.bounds.Bounded) :
    Predicate.Native.ValidContext file.prefixBytes (s.nativeInner c r) := by
  have env : ScalarExpression.ValidEnvironment file.prefixBytes s.ctx.scalarNames := by
    rw [← same]
    exact valid.2.2.1
  have base : ScalarMetadata.ContextReady s.ctx.scalarNames s.ctx.declarationCount s.ctx.elaborating := by
    rw [← same]
    exact valid.base
  have space := s.space allowed env.1
  have spare : s.ctx.scalarNames.length < ScalarExpression.maxBindings := by
    change s.ctx.scalarNames.length + 1 ≤ ScalarExpression.maxBindings at space
    omega
  obtain ⟨first, after, last⟩ := binder_valid allowed
  have names := ScalarExpression.validEnvironment_append env spare
    (item := s.row r.bounds) ⟨first, after, last, typed, typed, Or.inl ⟨rfl, rfl⟩⟩
  have ready := base.append_immutable (s.row r.bounds) rfl space
  have decl : c.declarationCount = s.ctx.declarationCount := congrArg ParseContext.declarationCount same
  have mode : c.elaborating = s.ctx.elaborating := congrArg ParseContext.elaborating same
  refine ⟨valid.1, valid.2.1, names, ?_, valid.arrays, valid.booleans, valid.mask, valid.bounds, valid.unit⟩
  change ScalarMetadata.ContextReady _ c.declarationCount c.elaborating
  rw [decl, mode]
  exact ready

/-- The physical entry is the widened outer flow followed by exactly one
immutable binding. It requires no nonempty-range premise. -/
theorem Checks.enter_flowReady {file : OriginalFile} {s : Site file} {h r}
    (checked : Checks s h r)
    (base : ScalarMetadata.ContextReady s.ctx.scalarNames s.ctx.declarationCount s.ctx.elaborating)
    (env : ScalarExpression.ValidEnvironment file.prefixBytes s.ctx.scalarNames)
    (ready : s.before.scan.FlowReady s.ctx) (typed : r.bounds.Bounded) :
    (s.enter r).scan.FlowReady (s.inner r) := by
  change ScalarMetadata.FlowReady (s.ctx.scalarNames ++ [s.row r.bounds]) s.ctx.declarationCount _
  rw [(checked.entered ready.compatible.count).1]
  exact (ScalarMetadata.FlowReady.append_immutable base
    (ScalarMetadata.FlowReady.widen base ready env) (s.row r.bounds) rfl typed).withPath _

theorem Checks.enter_validFlow {file : OriginalFile} {s : Site file} {c : Predicate.Native.Context} {h r}
    (checked : Checks s h r) (same : c.model = s.ctx)
    (valid : Predicate.Native.ValidContext file.prefixBytes c)
    (ready : Predicate.Native.ValidFlow c s.before.scan.facts) (typed : r.bounds.Bounded) :
    Predicate.Native.ValidFlow (s.nativeInner c r) (s.enter r).scan.facts := by
  have outer : s.before.scan.FlowReady s.ctx := by rw [← same]; exact ready.2
  have base : ScalarMetadata.ContextReady s.ctx.scalarNames s.ctx.declarationCount s.ctx.elaborating := by
    rw [← same]; exact valid.base
  have env : ScalarExpression.ValidEnvironment file.prefixBytes s.ctx.scalarNames := by
    rw [← same]; exact valid.2.2.1
  refine ⟨?_, ?_⟩
  · rw [(checked.entered outer.compatible.count).1]
    exact loopContext_bounded ready.1 _
  · have decl : c.declarationCount = s.ctx.declarationCount := congrArg ParseContext.declarationCount same
    change ScalarMetadata.FlowReady _ c.declarationCount _
    rw [decl]
    exact checked.enter_flowReady base env outer typed

/-- A loop exit keeps the outer frame for an empty range and otherwise
widens that frame. The body contributes its path, never its extra binder. -/
theorem exit_flowReady {text : Source} {ctx : ParseContext} {before : ActiveFlow}
    (base : ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating)
    (env : ScalarExpression.ValidEnvironment text ctx.scalarNames)
    (ready : ScalarMetadata.FlowReady ctx.scalarNames ctx.declarationCount before)
    (inside : ActiveFlow) (bounds : Integer.Interval) (definite : Bool) :
    ScalarMetadata.FlowReady ctx.scalarNames ctx.declarationCount (exitFacts ctx before inside bounds definite) := by
  unfold exitFacts
  split
  · exact ready
  · exact (ScalarMetadata.FlowReady.widen base ready env).withPath _

theorem exit_validFlow {text : Source} {c : Predicate.Native.Context} {before inside : ActiveFlow}
    (valid : Predicate.Native.ValidContext text c) (ready : Predicate.Native.ValidFlow c before)
    (path : inside.path.Bounded) (bounds : Integer.Interval) (definite : Bool) :
    Predicate.Native.ValidFlow c (exitFacts c.model before inside bounds definite) := by
  refine ⟨?_, exit_flowReady (ctx := c.model) valid.base valid.2.2.1 ready.2 inside bounds definite⟩
  unfold exitFacts
  split
  · exact ready.1
  · dsimp only
    split
    · exact path
    · exact PathFacts.Context.join_bounded ready.1 path

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Loop
