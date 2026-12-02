module

public import Silver.ScalarCallPhysicalLibrary
public import Silver.ScalarOutputReaderContractMeaning

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached.PhysicalSource
open Predicate ScalarExpression ScalarExpression.Native OutputReader FlatReader TailContracts
open Silver.SourceBridge
open Initializers.PackageNoCalls (groupEntry)

/-- Restricted Ada evaluation at a declaration selected by name from the
complete token stream. The result type and the evaluator are determined by
the routine and its actual arguments. -/
def Selected {Tree : Type} (source : Option (List String)) (render : Tree → List String)
    (declared : Tree) (interpret : Tree → Prop) : Prop := source = some (render declared) → interpret declared

def arithmeticCall (a : Physical) (f : FlatReader.Frame) (text : Source) (m : ArrayReadMode)
    (tree : OutputReader.Body) : OutputReader.Helper → Prop
  | .primary => ∀ p, p ≤ text.length + 1 → (a.readers m).read f text .primary p =
      tree.eval modelPrimitives (a.readers m) f text (positionLocals p false)
  | .factor => ∀ p, p ≤ text.length + 1 → (a.readers m).read f text .factor p =
      tree.eval modelPrimitives (a.readers m) f text (positionLocals p false)
  | .term => ∀ p, p ≤ text.length + 1 → (a.readers m).read f text .term p =
      tree.eval modelPrimitives (a.readers m) f text (positionLocals p false)
  | .expression => ∀ p sign, p ≤ text.length + 1 → a.expressionAt f text p sign m =
      tree.eval modelPrimitives (a.readers m) f text (positionLocals p sign)
  | .fold => ∀ v level, ValueDomain text v → (a.readers m).fold f text v level =
      tree.eval modelPrimitives (a.readers m) f text (operatorLocals v level)
  | .tailModel => ∀ v level, ValueDomain text v → (a.readers m).tailModel f text v level =
      tree.eval modelPrimitives (a.readers m) f text (operatorLocals v level)

def groupCall (a : Physical) (f : FlatReader.Frame) (text : Source) (m : ArrayReadMode)
    (tree : GroupSource.Expr) : GroupSource.Helper → Prop
  | .group => ∀ p, 0 < p → p ≤ text.length + 1 → (a.readers m).read f text .group p =
      tree.eval (a.groups m) f text (groupEntry p)
  | .step => ∀ v outer, ValueDomain text v → a.groupStepAt m f text v outer =
      tree.eval (a.groups m) f text {groupState v 0 with hasOuter := outer}
  | .tail => ∀ v n, ValueDomain text v → NaturalArgument n → a.groupTailAt m f text v n =
      tree.eval (a.groups m) f text (groupState v n)

/-- This is the frontend interpretation on the native Integer frame, also
covering default frames with separately supplied scalar names. Each rule
uses the body selected in the original file and that body's direct callees. -/
structure IntegerBodies (tokens : List String) (w : PhysicalWorkers) (f : FlatReader.Frame)
    (text : Source) (m : ArrayReadMode) : Prop where
  arithmetic : ∀ h : OutputReader.Helper, Selected (qualifiedExpressionBody h.name tokens) OutputReader.Body.render h.body
    (fun tree => arithmeticCall w.integer f text m tree h)
  grouping : ∀ h : GroupSource.Helper, Selected (qualifiedExpressionBody h.name tokens) GroupSource.Expr.render h.body
    (fun tree => groupCall w.integer f text m tree h)
  atom : Selected (qualifiedExpressionBody "read_atom" tokens) AtomSource.Body.render AtomSource.implementation (fun tree =>
    ∀ p, p ≤ text.length + 1 → (w.integer.readers m).read f text .atom p =
      tree.eval (AtomSource.modelCalls w.user (indexAt w.integer.expressionAt)) f text p m
        ⟨0, {}, ⟨0, 0⟩, 0, 0⟩ ScalarLiteral.invalid)
  signed : Selected (qualifiedExpressionBody "read_signed_term" tokens) SignedSource.Expr.render SignedSource.implementation (fun tree =>
    ∀ p sign, p ≤ text.length + 1 → (w.integer.readers m).signed f text p sign =
      tree.eval (w.integer.signCalls m) f text ⟨p, 0, 0, ScalarLiteral.invalid, sign⟩)

theorem IntegerBodies.equations {tokens w f text m} (exec : IntegerBodies tokens w f text m)
    (reader : OutputReader.Checked tokens) (groups : GroupSource.Checked tokens)
    (atom : AtomSource.Checked tokens) (signed : SignedSource.Checked tokens) :
    FlatReader.BodyEquations w.integer w.user f text m where
  atom := exec.atom atom.body
  group := exec.grouping .group (groups.implementation .group)
  primary := exec.arithmetic .primary (reader.implementation .primary)
  factor := exec.arithmetic .factor (reader.implementation .factor)
  term := exec.arithmetic .term (reader.implementation .term)
  signed := exec.signed signed.body
  integer := exec.arithmetic .expression (reader.implementation .expression)
  fold := exec.arithmetic .fold (reader.implementation .fold)
  operatorModel := exec.arithmetic .tailModel (reader.implementation .tailModel)
  step := exec.grouping .step (groups.implementation .step)
  groupModel := exec.grouping .tail (groups.implementation .tail)

theorem frame_domain {args : Workers.Inputs} {f : ActiveFlow} (valid : args.valid)
    (flow : Predicate.Native.ValidFlow args.context f) :
    FrameDomain args.text args.context (callFrame args f) := by
  obtain ⟨text, context, locals, subtypes, completed, mask, cells, library, formals, watch⟩ := valid
  exact ⟨rfl, text, context.2.2.1, mask, context.arrays, cells,
    Nat.le_trans context.base.count context.2.2.1.1, locals, subtypes, completed, library,
    flow.count_le context, flow.2.bounded, PackageBindings.NameSpan.typed_of_valid text.2 context.mask,
    formals, watch, fun _ => ⟨context, flow, rfl, rfl, rfl, rfl⟩⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached.PhysicalSource
