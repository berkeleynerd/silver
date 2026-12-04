module

public import Silver.ScalarCallReadEffectFrames

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.ReadEffects
open ScalarReadEffects PackageBindings ApplicationPackageFrameLayout Initializers

namespace Footprint

/-- Only invocation-global scalar cells enter the package footprint. Local
storage, text and array storage are held equal separately by frame agreement. -/
def scalarCells (frame : Packages.FrameLayout) (slot : Nat) : List ScalarProcedures.Cell :=
  match frame.integers slot with
  | .global identity => [.integer identity]
  | .local _ => []

def booleanCells (frame : Packages.FrameLayout) (slot : Nat) : List ScalarProcedures.Cell :=
  match frame.booleans slot with
  | .global identity => [.boolean identity]
  | .local _ => []

def integerExisting (frame : Packages.FrameLayout) (callees : Callee → List ScalarProcedures.Cell) : Integer.Expr → List ScalarProcedures.Cell
  | .literal _ | .snapshot _ => []
  | .name slot => scalarCells frame slot
  | .indexed _ index => integerExisting frame callees index
  | .positive term | .negative term | .absolute term | .parenthesized term => integerExisting frame callees term
  | .add a b | .subtract a b | .multiply a b | .divide a b | .modulo a b | .remainder a b =>
      List.append (integerExisting frame callees a) (integerExisting frame callees b)

def characterExisting (frame : Packages.FrameLayout) (callees : Callee → List ScalarProcedures.Cell) : Character.Expr → List ScalarProcedures.Cell
  | .literal _ | .reference _ => []
  | .indexed _ _ index => integerExisting frame callees index
  | .parenthesized term => characterExisting frame callees term

def stringExisting (frame : Packages.FrameLayout) (callees : Callee → List ScalarProcedures.Cell) : Bindings.Value → List ScalarProcedures.Cell
  | .literal _ | .reference _ | .argument => []
  | .image term => integerExisting frame callees term
  | .slice _ _ lower upper => List.append (integerExisting frame callees lower) (integerExisting frame callees upper)
  | .character term => characterExisting frame callees term
  | .replace _ _ index replacement => List.append (integerExisting frame callees index) (characterExisting frame callees replacement)

def collect (cells : List (List ScalarProcedures.Cell)) := cells.flatten

def conditionExisting (frame : Packages.FrameLayout) (callees : Callee → List ScalarProcedures.Cell) : Predicate.Condition → List ScalarProcedures.Cell
  | .inputValid | .booleanLiteral _ | .lengthCompare _ _ _ => []
  | .booleanName slot => booleanCells frame slot
  | .booleanArrayRead _ index => integerExisting frame callees index
  | .stringCompare _ a b => List.append (collect (a.map (stringExisting frame callees))) (collect (b.map (stringExisting frame callees)))
  | .scalarCompare _ a b => List.append (integerExisting frame callees a) (integerExisting frame callees b)
  | .characterCompare _ a b => List.append (characterExisting frame callees a) (characterExisting frame callees b)
  | .parenthesized term | .negated term => conditionExisting frame callees term
  | .andThen a b | .orElse a b | .eager _ a b | .booleanCompare _ a b =>
      List.append (conditionExisting frame callees a) (conditionExisting frame callees b)

def integer (frame : Packages.FrameLayout) (callees : Callee → List ScalarProcedures.Cell) : IntegerOperand → List ScalarProcedures.Cell
  | .existing term => integerExisting frame callees term
  | .call key => callees key.callee
  | .indexed _ index | .unary _ index => integer frame callees index
  | .binary _ a b => List.append (integer frame callees a) (integer frame callees b)

def text (frame : Packages.FrameLayout) (callees : Callee → List ScalarProcedures.Cell) : TextTerm → List ScalarProcedures.Cell
  | .literal _ | .reference _ | .argument => []
  | .image value | .characterAt _ value => integer frame callees value
  | .slice _ lower upper => List.append (integer frame callees lower) (integer frame callees upper)
  | .concatenate a b => List.append (text frame callees a) (text frame callees b)

def boolean (frame : Packages.FrameLayout) (callees : Callee → List ScalarProcedures.Cell) : BooleanOperand → List ScalarProcedures.Cell
  | .existing term => conditionExisting frame callees term
  | .call key => callees key.callee
  | .scalarCompare _ a b => List.append (integer frame callees a) (integer frame callees b)
  | .textCompare relation => List.append (text frame callees relation.left) (text frame callees relation.right)
  | .indexed _ index => integer frame callees index
  | .grouped term | .negated term => boolean frame callees term
  | .shortCircuit _ a b | .eager _ a b => List.append (boolean frame callees a) (boolean frame callees b)

def actual (frame : Packages.FrameLayout) (callees : Callee → List ScalarProcedures.Cell) : ExpressionActual → List ScalarProcedures.Cell
  | .integer term => integer frame callees term
  | .boolean term => boolean frame callees term
  | .array _ _ => []

/-- Entries already contain all nested sites. Reading their written actuals
once avoids introducing a second recursive call interpreter. Selector labels
never enter the operand tree. The source correspondence proves table coverage. -/
def arguments (frame : Packages.FrameLayout) (callees : Callee → List ScalarProcedures.Cell) (entry : Entry ExpressionActual) : List ScalarProcedures.Cell :=
  collect (entry.written.map fun arg => actual frame callees arg.2.value)

def complete (frame : Packages.FrameLayout) (callees : Callee → List ScalarProcedures.Cell) (term : ExpressionActual) (entries : List (Entry ExpressionActual)) : List ScalarProcedures.Cell :=
  List.append (actual frame callees term) (collect (entries.map (arguments frame callees)))


end Footprint

/-- A footprint names semantic private cells, independently of the native
bitmask. The library-prefix invariant supplies only earlier callees' summaries. -/
def Covers (info : Metadata) (cells : List ScalarProcedures.Cell) (effect : ReadEffect) : Prop :=
  ∀ cell ∈ cells, cell ∈ info.effectCells effect.stateReads

theorem Covers.nil (info : Metadata) (effect : ReadEffect) : Covers info [] effect := by
  intro cell member
  contradiction

theorem Covers.append {info : Metadata} (capacity : info.states.length ≤ maxStates)
    {a b : List ScalarProcedures.Cell} {left right : ReadEffect}
    (l : Covers info a left) (r : Covers info b right) :
    Covers info (a ++ b) (unionReads left right) := by
  intro cell member
  rcases List.mem_append.mp member with first | second
  · obtain ⟨index, active, bit, same⟩ := (info.mem_effectCells _ _).mp (l cell first)
    apply (info.mem_effectCells _ _).mpr
    refine ⟨index, active, ?_, same⟩
    rw [unionReads_bit left right (index + 1) (by omega) (by omega), bit]
    rfl
  · obtain ⟨index, active, bit, same⟩ := (info.mem_effectCells _ _).mp (r cell second)
    apply (info.mem_effectCells _ _).mpr
    refine ⟨index, active, ?_, same⟩
    rw [unionReads_bit left right (index + 1) (by omega) (by omega), bit, Bool.or_true]

theorem Covers.collect {info : Metadata} (capacity : info.states.length ≤ maxStates)
    {cells : α → List ScalarProcedures.Cell} {effects : α → ReadEffect} (items : List α)
    (each : ∀ item ∈ items, Covers info (cells item) (effects item)) :
    Covers info (Footprint.collect (items.map cells)) (collectReads (items.map effects)) := by
  induction items with
  | nil => exact Covers.nil _ _
  | cons head tail ih =>
      exact Covers.append capacity (each head List.mem_cons_self)
        (ih (fun item member => each item (List.mem_cons_of_mem _ member)))

section Coverage
variable (ctx : Context) (enabled : ctx.packageReads)
  (capacity : ctx.catalog.library.states.length ≤ maxStates) (bound : Nat)
  (callees : Callee → List ScalarProcedures.Cell)
  (earlier : ∀ key, Covers ctx.catalog.library (callees key.callee) (calleeRead ctx key))

include enabled capacity

private theorem scalar_covered (slot : Nat) :
    Covers ctx.catalog.library (Footprint.scalarCells (layout bound ctx.catalog.library ctx.names) slot)
      (scalarRead ctx slot) := by
  intro cell member
  unfold Footprint.scalarCells at member
  cases placed : (layout bound ctx.catalog.library ctx.names).integers slot with
  | «local» identity => simp only [placed, List.not_mem_nil] at member
  | global identity =>
      simp only [placed, List.mem_singleton] at member
      subst cell
      exact scalar_frame_read ctx enabled capacity bound slot identity placed

private theorem boolean_covered (slot : Nat) :
    Covers ctx.catalog.library (Footprint.booleanCells (layout bound ctx.catalog.library ctx.names) slot)
      (booleanRead ctx slot) := by
  intro cell member
  unfold Footprint.booleanCells at member
  cases placed : (layout bound ctx.catalog.library ctx.names).booleans slot with
  | «local» identity => simp only [placed, List.not_mem_nil] at member
  | global identity =>
      simp only [placed, List.mem_singleton] at member
      subst cell
      exact boolean_frame_read ctx enabled capacity bound slot identity placed

theorem integerExisting_covered (term : Integer.Expr) :
    Covers ctx.catalog.library (Footprint.integerExisting (layout bound ctx.catalog.library ctx.names) callees term)
      (integerExisting ctx term) := by
  induction term with
  | literal | snapshot => exact Covers.nil _ _
  | name slot => exact scalar_covered ctx enabled capacity bound slot
  | indexed _ _ ih | positive _ ih | negative _ ih | absolute _ ih | parenthesized _ ih => exact ih
  | add _ _ ihl ihr | subtract _ _ ihl ihr | multiply _ _ ihl ihr | divide _ _ ihl ihr | modulo _ _ ihl ihr | remainder _ _ ihl ihr => exact Covers.append capacity ihl ihr

theorem characterExisting_covered (term : Character.Expr) :
    Covers ctx.catalog.library (Footprint.characterExisting (layout bound ctx.catalog.library ctx.names) callees term)
      (characterExisting ctx term) := by
  induction term with
  | literal | reference => exact Covers.nil _ _
  | indexed _ _ index => exact integerExisting_covered ctx enabled capacity bound callees index
  | parenthesized _ ih => exact ih

theorem stringExisting_covered (term : Bindings.Value) :
    Covers ctx.catalog.library (Footprint.stringExisting (layout bound ctx.catalog.library ctx.names) callees term)
      (stringExisting ctx term) := by
  cases term with
  | literal | reference | argument => exact Covers.nil _ _
  | image value => exact integerExisting_covered ctx enabled capacity bound callees value
  | slice _ _ lower upper =>
      exact Covers.append capacity
        (integerExisting_covered ctx enabled capacity bound callees lower)
        (integerExisting_covered ctx enabled capacity bound callees upper)
  | character value => exact characterExisting_covered ctx enabled capacity bound callees value
  | replace _ _ index replacement =>
      exact Covers.append capacity
        (integerExisting_covered ctx enabled capacity bound callees index)
        (characterExisting_covered ctx enabled capacity bound callees replacement)

theorem conditionExisting_covered (term : Predicate.Condition) :
    Covers ctx.catalog.library (Footprint.conditionExisting (layout bound ctx.catalog.library ctx.names) callees term)
      (conditionExisting ctx term) := by
  induction term with
  | inputValid | booleanLiteral | lengthCompare => exact Covers.nil _ _
  | booleanName slot => exact boolean_covered ctx enabled capacity bound slot
  | booleanArrayRead _ index => exact integerExisting_covered ctx enabled capacity bound callees index
  | stringCompare _ a b =>
      exact Covers.append capacity
        (Covers.collect capacity a (fun value _ => stringExisting_covered ctx enabled capacity bound callees value))
        (Covers.collect capacity b (fun value _ => stringExisting_covered ctx enabled capacity bound callees value))
  | scalarCompare _ a b =>
      exact Covers.append capacity
        (integerExisting_covered ctx enabled capacity bound callees a)
        (integerExisting_covered ctx enabled capacity bound callees b)
  | characterCompare _ a b =>
      exact Covers.append capacity
        (characterExisting_covered ctx enabled capacity bound callees a)
        (characterExisting_covered ctx enabled capacity bound callees b)
  | parenthesized _ ih | negated _ ih => exact ih
  | andThen _ _ ihl ihr | orElse _ _ ihl ihr | eager _ _ _ ihl ihr | booleanCompare _ _ _ ihl ihr =>
      exact Covers.append capacity ihl ihr

include earlier

theorem integer_covered (term : IntegerOperand) :
    Covers ctx.catalog.library (Footprint.integer (layout bound ctx.catalog.library ctx.names) callees term)
      (integer ctx term) := by
  induction term with
  | existing value => exact integerExisting_covered ctx enabled capacity bound callees value
  | call key => exact earlier key
  | indexed _ _ ih | unary _ _ ih => exact ih
  | binary _ _ _ ihl ihr => exact Covers.append capacity ihl ihr

theorem text_covered (term : TextTerm) :
    Covers ctx.catalog.library (Footprint.text (layout bound ctx.catalog.library ctx.names) callees term)
      (text ctx term) := by
  induction term with
  | literal | reference | argument => exact Covers.nil _ _
  | image value | characterAt _ value => exact integer_covered ctx enabled capacity bound callees earlier value
  | slice _ lower upper =>
      exact Covers.append capacity
        (integer_covered ctx enabled capacity bound callees earlier lower)
        (integer_covered ctx enabled capacity bound callees earlier upper)
  | concatenate _ _ ihl ihr => exact Covers.append capacity ihl ihr

theorem boolean_covered_mixed (term : BooleanOperand) :
    Covers ctx.catalog.library (Footprint.boolean (layout bound ctx.catalog.library ctx.names) callees term)
      (boolean ctx term) := by
  induction term with
  | existing value => exact conditionExisting_covered ctx enabled capacity bound callees value
  | call key => exact earlier key
  | scalarCompare _ a b =>
      exact Covers.append capacity
        (integer_covered ctx enabled capacity bound callees earlier a)
        (integer_covered ctx enabled capacity bound callees earlier b)
  | textCompare relation =>
      exact Covers.append capacity
        (text_covered ctx enabled capacity bound callees earlier relation.left)
        (text_covered ctx enabled capacity bound callees earlier relation.right)
  | indexed _ index => exact integer_covered ctx enabled capacity bound callees earlier index
  | grouped _ ih | negated _ ih => exact ih
  | shortCircuit _ _ _ ihl ihr | eager _ _ _ ihl ihr => exact Covers.append capacity ihl ihr

theorem actual_covered (term : ExpressionActual) :
    Covers ctx.catalog.library (Footprint.actual (layout bound ctx.catalog.library ctx.names) callees term)
      (actual ctx term) := by
  cases term with
  | integer value => exact integer_covered ctx enabled capacity bound callees earlier value
  | boolean value => exact boolean_covered_mixed ctx enabled capacity bound callees earlier value
  | array => exact Covers.nil _ _

theorem arguments_covered (entry : Entry ExpressionActual) :
    Covers ctx.catalog.library (Footprint.arguments (layout bound ctx.catalog.library ctx.names) callees entry)
      (arguments ctx entry) :=
  Covers.collect capacity entry.written (fun arg _ => actual_covered ctx enabled capacity bound callees earlier arg.2.value)

/-- Every direct or nested actual read and every earlier callee read is covered
by the concrete original-source collector. No operand-wide soundness premise
is supplied: only the established earlier library entries enter this induction. -/
theorem complete_covered (term : ExpressionActual) (entries : List (Entry ExpressionActual)) :
    Covers ctx.catalog.library (Footprint.complete (layout bound ctx.catalog.library ctx.names) callees term entries)
      (complete ctx term entries) :=
  Covers.append capacity (actual_covered ctx enabled capacity bound callees earlier term)
    (Covers.collect capacity entries (fun entry _ => arguments_covered ctx enabled capacity bound callees earlier entry))

end Coverage
end Silver.ScalarFunctions.Occurrence.ReadEffects
