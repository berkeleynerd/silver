module

public import Silver.ScalarInitializerPackageNoCallsGroup
public import Silver.ScalarOutputSignedSource

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls
open ScalarExpression ScalarExpression.Native ScalarExpression.Native.OutputReader ScalarExpression.Precedence

def nonlocalPrimary (user array) (f : AtomSource.Frame) (text : Source) :=
  readPrimaryAt user array text f.names f.maskFirst f.maskAfter

def groupEntry (p : Nat) : GroupSource.State := ⟨p, 0, false, ⟨0, 0⟩, fun _ => fullInvalid⟩

/-- The original helper calls retain their masks, catalogue and default
read policy throughout the nonlocal Package_Object_At expression. -/
def readerCallbacks
    (user : Source → Predicate.ParseContext → Nat → Predicate.ActiveFlow → Visibility.Catalog →
      PackageBindings.ScalarKind → PackageBindings.NameSpan → ArrayReadMode → ScalarReadEffects.WatchedObject →
      ArrayBindings.InitializerCells.Storage → FullResult)
    (array : AtomSource.Frame → Source → Nat → Nat → FullResult) : ReaderCalls AtomSource.Frame where
  read f text helper p :=
    let primary := nonlocalPrimary user array f text
    match helper with
    | .atom => AtomSource.evaluate (AtomSource.modelCalls user array) f text p .allElements
    | .group => GroupSource.groupBody.eval (groupCallbacks (nonlocalPrimary user array)) f text (groupEntry p)
    | .primary => primary p
    | .factor => factor text primary p
    | .term => term text primary p
  signed f text p sign := SignedSource.implementation.eval (SignedSource.modelCalls (nonlocalPrimary user array)) f text
    ⟨p, 0, 0, ScalarLiteral.invalid, sign⟩
  tail := (groupCallbacks (nonlocalPrimary user array)).tail
  fold f text v level := fold text level (if level = .multiplying then factor text (nonlocalPrimary user array f text)
    else term text (nonlocalPrimary user array f text)) v
  tailModel := (groupCallbacks (nonlocalPrimary user array)).tail

theorem primary_source (user array) {text : Source} (valid : ValidText text)
    {names : ScalarExpression.Environment} (table : ValidEnvironment text names) {first after : Nat}
    (mask : PackageBindings.validName ⟨1, text⟩ ⟨first, after⟩ = true)
    (l : OutputReader.Locals) (bound : l.cursor .position ≤ text.length + 1) :
    OutputReader.primaryBody.eval modelPrimitives (readerCallbacks user array) (frame names first after) text l =
      readPrimaryAt user array text names first after (l.cursor .position) := by
  rw [OutputReader.primary_denotation]
  unfold readPrimaryAt
  dsimp only [modelPrimitives]
  by_cases bare : symbol text (l.cursor .position) 40 = 0
  · simp only [bare, ↓reduceIte]; rfl
  · have within := (symbol_bounds bound bare).2
    simp only [bare, ↓reduceIte, dite_eq_left within]
    exact group_source user array valid table mask (groupEntry _) within

theorem factor_source (user array) (f : AtomSource.Frame) (text : Source) (l : OutputReader.Locals) :
    OutputReader.factorBody.eval modelPrimitives (readerCallbacks user array) f text l =
      (readerCallbacks user array).read f text .factor (l.cursor .position) :=
  factor_model _ _ _ _

theorem term_source (user array) (f : AtomSource.Frame) (text : Source) (l : OutputReader.Locals) :
    OutputReader.termBody.eval modelPrimitives (readerCallbacks user array) f text l =
      (readerCallbacks user array).read f text .term (l.cursor .position) := by
  rw [OutputReader.term_denotation]
  rfl

theorem fold_source (user array) (f : AtomSource.Frame) (text : Source) (l : OutputReader.Locals) :
    foldBody.eval modelPrimitives (readerCallbacks user array) f text l =
      (readerCallbacks user array).fold f text (l.result .value) l.level := by
  rw [fold_model]
  cases level : l.level <;> rfl

/-- The typed body of Read_Integer_Expression invokes the original signed
term and adding tail. The outer call uses the package declaration's explicit
name mask and elaboration defaults. -/
theorem integer_source (user array) {text : Source} (valid : ValidText text)
    {names : ScalarExpression.Environment} (table : ValidEnvironment text names) {first after : Nat}
    (mask : PackageBindings.validName ⟨1, text⟩ ⟨first, after⟩ = true)
    (l : OutputReader.Locals) (bound : l.cursor .position ≤ text.length + 1) :
    OutputReader.expressionBody.eval modelPrimitives (readerCallbacks user array) (frame names first after) text l =
      unobserved (ScalarExpression.read text (l.cursor .position) names first after l.allowSign (elaborating := true)) := by
  rw [OutputReader.expression_denotation]
  change (if (SignedSource.implementation.eval _ _ text _).after = 0 then fullInvalid
    else tail text .adding (term text (readPrimaryAt user array text names first after))
      (SignedSource.implementation.eval _ _ text _)) = _
  rw [SignedSource.model]
  exact readInteger_value user array valid table bound mask l.allowSign

end Silver.ScalarFunctions.Initializers.PackageNoCalls
