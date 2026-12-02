module

public import Silver.PredicateNativeStaticLeaves
public import Silver.PredicateAdapter
public import Silver.ApplicationStaticBooleanReaderImports
public import Silver.ScalarInitializerFlatWitness
public import Silver.ScalarsNativeSourceBridge

@[expose] public section

namespace Silver.BooleanElaboration.Native.SourceImports.Current
open Compose
open ScalarExpression.Native.OutputReader

/-- Static_Boolean_Relation supplies only the source, position, scalar names
and Elaborating => True. All other reader parameters use the written defaults. -/
def integerFrame (names : ScalarExpression.Environment) : FlatReader.Frame :=
  FlatReader.defaultFrame names 0 0 {} (ArrayBindings.InitializerCells.ofList []) true

structure IntegerReader where
  physical : FlatReader.Physical
  user : FlatReader.UserCall
  definitions : ∀ text, Expressions.ValidText text → ∀ names, ScalarExpression.ValidEnvironment text names →
    (∀ mode, FlatReader.BodyEquations physical user (integerFrame names) text mode) ∧
    (∀ mode, FlatReader.Returns physical (integerFrame names) text mode) ∧
    (∀ mode, TailContracts.Refines (physical.readers mode) (physical.groups mode) (integerFrame names) text)

def IntegerReader.canonical (user : FlatReader.UserCall) : IntegerReader where
  physical := FlatReader.canonical user
  user := user
  definitions text valid names named := by
    have table := ArrayBindings.ValidTable.emptyItems (ArrayBindings.valid_empty_types text)
    have values : ArrayBindings.ValidInitials [] := by simp [ArrayBindings.ValidInitials]
    have domain := FlatReader.defaultFrame_domain valid named (first := 0) (after := 0) (Or.inl ⟨rfl, rfl⟩) table values true
    exact FlatReader.default_witness user domain rfl

theorem IntegerReader.result (reader : IntegerReader) {text : Source} {names : ScalarExpression.Environment}
    {position : Nat} (valid : Expressions.ValidText text) (named : ScalarExpression.ValidEnvironment text names)
    (within : position ≤ text.length + 1) :
    reader.physical.expressionAt (integerFrame names) text position true .allElements =
      ⟨ScalarExpression.read text position names (elaborating := true), ScalarReadEffects.noReads⟩ := by
  obtain ⟨bodies, returns, workers⟩ := reader.definitions text valid names named
  have table := ArrayBindings.ValidTable.emptyItems (ArrayBindings.valid_empty_types text)
  have values : ArrayBindings.ValidInitials [] := by simp [ArrayBindings.ValidInitials]
  have result := FlatReader.physical_default_table reader.physical reader.user valid named
    (first := 0) (after := 0) (Or.inl ⟨rfl, rfl⟩) table values true true .allElements within bodies returns workers
  rw [ScalarExpression.Native.table_read_empty] at result
  exact result

def nativeToken : Token → Predicate.Native.Token
  | .leftParenthesis => .leftParenthesis
  | .rightParenthesis => .rightParenthesis
  | .notKeyword => .notKeyword

/-- All three static recursive stages share the actual calls of the fourth
stage. The relation's Integer reads evaluate the complete current reader. -/
def imports (predicate : Predicate.Native.Calls) (integer : IntegerReader) : Imports where
  take text position token := predicate.take text position (nativeToken token)
  reference := predicate.readReference
  lookup := predicate.booleanQualifiedLookup
  nameIs := predicate.nameIs
  booleanAtom text frame position := predicate.booleanAtom text
    (Predicate.Adapter.contextExpr.eval Predicate.BodyNative.modelCalls {scan := ⟨frame, false, false⟩}) position
  scalar text position names := (integer.physical.expressionAt (integerFrame names) text position true .allElements).toResult
  comparison := predicate.comparison
  chain text position := decodeChain (predicate.chainToken text position)
  chainAfter text position operator := match operator with
    | none => 0
    | some op => predicate.chainAfter text position (encodeChain op)

/-- This proof evaluates the original four unchanged predicate leaves. It
needs their name/token primitives and their individual body equations. -/
theorem imports_meaning {predicate : Predicate.Native.Calls} (primitives : Predicate.Native.StaticLeafPrimitives predicate)
    (bodies : Predicate.Native.StaticLeafBodies predicate) (integer : IntegerReader) :
    Meaning (imports predicate integer) where
  take text valid position token within := by
    change predicate.take text position _ = _
    rw [primitives.take text valid position (nativeToken token) within]
    cases token <;> rfl
  reference text valid position within := primitives.readReference text valid position within
  lookup text valid names first after qualifierFirst qualifierAfter named firstBound afterBound qualifier :=
    primitives.booleanQualifiedLookup text valid names first after qualifierFirst qualifierAfter named firstBound afterBound qualifier
  nameIs text valid first after word name positive bound := primitives.nameIs text valid first after word name positive bound
  booleanAtom text state position domain := by
    exact bodies.booleanAtom_meaning primitives text domain.textValid _ (Predicate.Adapter.context_valid text
      ⟨state, false, false⟩ domain.frameDomain) position domain.cursor
  scalar text valid position names within named :=
    congrArg ScalarExpression.Native.FullResult.toResult (integer.result valid named within)
  comparison text valid position within := bodies.comparison_meaning primitives text valid position within
  chain text valid position within := by
    change decodeChain (predicate.chainToken text position) = _
    rw [bodies.chainToken_meaning primitives text valid position within]
    exact decode_chain_model text position
  chainAfter text valid position operator within := by
    cases operator with
    | none => rfl
    | some op =>
      change predicate.chainAfter text position (encodeChain op) = _
      rw [bodies.chainAfter_meaning primitives text valid position (encodeChain op) within (by cases op <;> rfl)]
      cases op <;> rfl

/-- The library records the raw recursive statement bodies and their actual
native cursor contracts. Its static result equations follow by normalization. -/
structure Library where
  predicate : Predicate.Native.Calls
  primitives : Predicate.Native.StaticLeafPrimitives predicate
  predicates : Predicate.Native.StaticLeafBodies predicate
  integer : IntegerReader
  readers : ReaderStage → Reader
  original : OriginalBodies (imports predicate integer) readers
  contracts : ReaderContracts readers

def Library.condition (library : Library) : Reader := library.readers .condition

def Library.checkedReaders (library : Library) : CheckedReaders :=
  ⟨library.readers, library.original.normalized
    (imports_meaning library.primitives library.predicates library.integer) library.contracts⟩

/-- The two Is_Empty sites take the actual scalar operands produced by the
original declarations and right assignment. Their checked implementation is
total on interval records. -/
theorem Library.scalar_empty (library : Library) (comparison : Integer.Native.Calls)
    (source : Integer.NativeSourceBridge.InterpretedSource comparison) (initial : Relation.Frame)
    (which : Relation.ScalarLocal) :
    let current := imports library.predicate library.integer
    let factor := library.readers .factor
    let declared := Relation.declarations.foldl (Relation.Declaration.eval current factor) initial
    let operands := declared.setScalar .right ((Relation.Expr.readScalar (.afterComparison (.comparison .scalar))).eval current factor declared)
    comparison .isEmpty ((operands.scalars which).bounds) =
      (Relation.Expr.empty (.bounds (.scalar which))).eval current factor operands := by
  rw [Integer.NativeSourceBridge.interpreted_functions comparison source .isEmpty]
  rfl

private theorem restore_tail {calls : Imports} (meaning : Meaning calls) {text : Source}
    (valid : Expressions.ValidText text) {frame : ParserState} {relation : Reader}
    (bounds : BoundedReader relation text frame) {selected input output}
    (run : TailExec modelImports relation text frame selected input output) (within : input.after ≤ text.length + 1) :
    TailExec calls relation text frame selected input output := by
  induction run with
  | finished step => exact .finished ((meaning.tail_step valid frame relation _ _ within).trans step)
  | @next input middle output step _ ih =>
    obtain ⟨operator, _, _, _, update⟩ := tail_next_source step
    have limit : middle.after ≤ text.length + 1 := by
      rw [update]
      exact (bounds _ (Predicate.chainAfter_bound text _ operator within)).limit
    exact .next ((meaning.tail_step valid frame relation _ _ within).trans step) (ih limit)

/-- The unique bounded recursive family executes all four original bodies
with their physical imported calls, including each condition-loop iteration. -/
theorem original_bodies {calls : Imports} (meaning : Meaning calls) {tokens : List String}
    (checked : SourceChecks.Checked tokens) : OriginalBodies calls closedReader where
  primary text frame position domain := by
    rw [(closed_body_reads tokens checked).primary text frame position domain, primary_body_denotation,
      primary_body_denotation]
    exact (meaning.primary domain _ (closedReader_bounds text frame .condition)).symm
  factor text frame position domain := by
    rw [(closed_body_reads tokens checked).factor text frame position domain, factor_body_denotation,
      factor_body_denotation]
    exact (meaning.factor domain _).symm
  relation initial domain := by
    rw [(closed_body_reads tokens checked).relation initial domain, Relation.denotation, Relation.denotation]
    exact (meaning.relation domain _ (closedReader_bounds initial.text initial.state .factor)).symm
  condition initial domain := by
    have run := (Condition.body_denotation modelImports (closedReader .relation) initial _).mp
      ((closed_body_reads tokens checked).condition initial domain)
    apply (Condition.body_denotation calls (closedReader .relation) initial _).mpr
    unfold ConditionExec at run ⊢
    dsimp only at run ⊢
    have bounds : BoundedReader (closedReader .relation) initial.text initial.state :=
      closedReader_bounds initial.text initial.state .relation
    have within := (bounds initial.position domain.cursor).limit
    split at run
    · rename_i failed
      simpa only [failed, ↓reduceIte] using run
    · rename_i present
      simp only [present, ↓reduceIte]
      rw [meaning.chain initial.text domain.textValid
        (closedReader .relation initial.text initial.state initial.position).after within]
      exact restore_tail meaning domain.textValid bounds run within

/-- Install the selected predicate source bodies with the original name and
token primitives. The Boolean recursion and all of its return contracts are
constructed; the caller supplies only the physical Integer and primitive imports. -/
def Library.fromSource {tokens : List String} (checked : SourceChecks.Checked tokens)
    (primitive : Predicate.Native.Calls) (names : Predicate.Native.StaticLeafPrimitives primitive)
    (integer : IntegerReader) : Library where
  predicate := Predicate.Native.StaticLeafBodies.interpret primitive
  primitives := Predicate.Native.StaticLeafBodies.interpreted_primitives primitive names
  predicates := Predicate.Native.StaticLeafBodies.interpreted primitive
  integer := integer
  readers := closedReader
  original := original_bodies (imports_meaning (Predicate.Native.StaticLeafBodies.interpreted_primitives primitive names)
    (Predicate.Native.StaticLeafBodies.interpreted primitive) integer) checked
  contracts stage text frame position domain := by
    by_cases missing : (closedReader stage text frame position).after = 0
    · exact .inl missing
    · exact .inr (closedReader_bounds text frame stage position domain.cursor missing)

/-- With the default catalogue no user call can be reached. The source reader
therefore realizes the same closed Boolean family for every user callback. -/
def Library.canonical {tokens : List String} (checked : SourceChecks.Checked tokens)
    (user : FlatReader.UserCall) : Library :=
  Library.fromSource checked Predicate.Native.modelCalls (by constructor <;> intros <;> rfl) (.canonical user)

end Silver.BooleanElaboration.Native.SourceImports.Current
