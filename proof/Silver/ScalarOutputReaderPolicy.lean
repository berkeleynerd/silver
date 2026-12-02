module

public import Silver.ScalarOutputReaderContractMeaning

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.Contracts.Policy

open Silver.SourceBridge Precedence FlatReader TailContracts
open ScalarReadEffects

/-- The two local predicate calls which occur inside the five declarations
retain the catalogue, watch and returned mask passed by their caller. -/
structure Calls where
  catalog : Source → ScalarFunctions.Visibility.Catalog → Prop
  effect : ScalarFunctions.Visibility.Catalog → WatchedObject → ReadEffect → Prop

inductive Clause
  | locals | subtypes | completed | catalog | validContextFlow | matchingTables
  | within | watch | role | effect | failedMask

def Clause.tokens : Clause → List String
  | .locals => expectedTokens "Functions.Valid_Metadata (Text, Catalog.Locals)"
  | .subtypes => expectedTokens "Valid_Subtypes (Text, Catalog.Type_Names)"
  | .completed => expectedTokens "Catalog.Library_Info.Completed <= Catalog.Library_Info.Routine_Count"
  | .catalog => expectedTokens "Valid_Function_Catalog (Text, Catalog)"
  | .validContextFlow => expectedTokens "(if Catalog.Role /= No_User_Calls then Valid_Context (Text, Context) and then Valid_Flow (Context, Facts))"
  | .matchingTables => expectedTokens "Catalog.Role = No_User_Calls or else (Names = Context.Scalar_Names and then Arrays = Context.Array_Names and then Elaborating = Context.Elaborating and then Declaration_Count = Context.Declaration_Count)"
  | .within => expectedTokens "Packages.Within (Reads.State_Reads, Catalog.Library_Info.State_Count)"
  | .watch => expectedTokens "(if not Watch.Present then not Reads.Watched_Object)"
  | .role => expectedTokens "(if Catalog.Role in No_User_Calls | Closed_Local then Reads.State_Reads = Packages.Empty_State_Set else (declare State : constant Packages.State_Id := Scalar_Expressions.Private_State_Of (Catalog.Library_Info, Watch); begin (if State /= 0 then Reads.Watched_Object = Reads.State_Reads (State))))"
  | .effect => expectedTokens "Valid_Read_Effect (Catalog, Watch, Reads)"
  | .failedMask => expectedTokens "(if After = 0 then Reads = Scalar_Expressions.No_Reads)"

def Clause.holds (calls : Calls) (text : Source) (c : Predicate.Native.Context) (f : Frame) (v : FullResult) : Clause → Prop
  | .locals => FunctionBindings.ValidMetadata text f.catalog.locals
  | .subtypes => IntegerSubtypes.ValidEnvironment text f.catalog.subtypes
  | .completed => f.catalog.library.completed ≤ f.catalog.library.routines.length
  | .catalog => calls.catalog text f.catalog
  | .validContextFlow => f.catalog.role ≠ .noUserCalls → Predicate.Native.ValidContext text c ∧ Predicate.Native.ValidFlow c f.facts
  | .matchingTables => f.catalog.role = .noUserCalls ∨
      f.names = c.scalarNames ∧ f.arrays = c.arrayTable ∧ f.elaborating = c.elaborating ∧ f.declarationCount = c.declarationCount
  | .within => PackageBindings.within v.reads.stateReads f.catalog.library.states.length = true
  | .watch => f.watch = none → v.reads.watchedObject = false
  | .role =>
    match f.catalog.role with
    | .noUserCalls | .closedLocal => v.reads.stateReads = PackageBindings.emptyStateSet
    | .main | .packageRoutine =>
      let state := privateStateOf f.catalog.library f.watch
      state ≠ 0 → v.reads.watchedObject = v.reads.stateReads.get state
  | .effect => calls.effect f.catalog f.watch v.reads
  | .failedMask => v.after = 0 → v.reads = noReads

inductive Body
  | test (c : Clause)
  | both (c : Clause) (next : Body)

def Body.tokens : Body → List String
  | .test c => c.tokens
  | .both c next => c.tokens ++ ["and", "then"] ++ next.tokens

def Body.holds (calls : Calls) (text : Source) (c : Predicate.Native.Context) (f : Frame) (v : FullResult) : Body → Prop
  | .test a => a.holds calls text c f v
  | .both a next => a.holds calls text c f v ∧ next.holds calls text c f v

inductive Helper | catalog | inputs | tables | effect | result

def Helper.name : Helper → String
  | .catalog => "valid_function_catalog"
  | .inputs => "valid_read_inputs"
  | .tables => "same_read_tables"
  | .effect => "valid_read_effect"
  | .result => "valid_result_reads"

def Helper.header : Helper → List String
  | .catalog => expectedTokens "(Text : String; Catalog : Function_Catalog) return Boolean"
  | .inputs => expectedTokens "(Text : String; Context : Body_Context; Facts : Scalar_Flow; Catalog : Function_Catalog) return Boolean"
  | .tables => expectedTokens "(Context : Body_Context; Catalog : Function_Catalog; Names : Scalar_Expressions.Environment; Arrays : Array_Bindings.Metadata; Elaborating : Boolean; Declaration_Count : Scalar_Expressions.Binding_Count) return Boolean"
  | .effect => expectedTokens "(Catalog : Function_Catalog; Watch : Watched_Object; Reads : Scalar_Expressions.Read_Effect) return Boolean"
  | .result => expectedTokens "(Catalog : Function_Catalog; Watch : Watched_Object; After : Literal_Position; Reads : Scalar_Expressions.Read_Effect) return Boolean"

def Helper.aspects : Helper → List String
  | .catalog | .inputs => expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length"
  | .tables | .effect | .result => expectedTokens "with Ghost => Static, Global => null"

def Helper.body : Helper → Body
  | .catalog => .both .locals (.both .subtypes (.test .completed))
  | .inputs => .both .catalog (.test .validContextFlow)
  | .tables => .test .matchingTables
  | .effect => .both .within (.both .watch (.test .role))
  | .result => .both .effect (.test .failedMask)

structure Checked (tokens : List String) : Prop where
  header : ∀ h : Helper, functionHeader h.name "is" tokens = some h.header
  expression : ∀ h : Helper, expressionDeclaration h.name tokens = some (h.body.tokens, h.aspects)

/-- The native predicate calls are interpreted from their selected bodies at
the same arguments. A no-functions catalogue bypasses both table equality
and context/flow validity. Local metadata and the completed count still apply. -/
theorem Checked.frame_domain {tokens} (source : Checked tokens) (calls : Calls) (text : Source)
    (c : Predicate.Native.Context) (f : Frame) (v : FullResult)
    (catalog : calls.catalog text f.catalog ↔ Helper.catalog.body.holds calls text c f v) :
    expressionDeclaration Helper.inputs.name tokens = some (Helper.inputs.body.tokens, Helper.inputs.aspects) ∧
    expressionDeclaration Helper.tables.name tokens = some (Helper.tables.body.tokens, Helper.tables.aspects) ∧
    (FrameDomain text c f ↔ f.execContext = c.model ∧ Compose.Expressions.ValidText text ∧
      ValidEnvironment text f.names ∧ (⟨f.maskFirst, f.maskAfter⟩ : Named.NameState).Valid text ∧
      ArrayBindings.ValidTable text f.arrays ∧
      (∀ slot, 0 < slot → slot ≤ ArrayBindings.maxElements → (f.initials slot).Bounded) ∧
      f.declarationCount ≤ Silver.ScalarExpression.maxBindings ∧ f.catalog.library.Typed ∧
      f.facts.count ≤ Silver.ScalarExpression.maxBindings ∧ f.facts.model.scalars.Bounded ∧
      (⟨f.execContext.maskFirst, f.execContext.maskAfter⟩ : PackageBindings.NameSpan).Typed ∧
      ScalarFunctions.Visibility.FormalNamesTyped f.catalog.formals ∧ WatchedObject.Typed f.watch ∧
      Helper.inputs.body.holds calls text c f v ∧
      Helper.tables.body.holds calls text c f v) := by
  refine ⟨source.expression .inputs, source.expression .tables, ?_⟩
  simp only [Helper.body, Body.holds, Clause.holds] at catalog ⊢
  rw [catalog]
  unfold FrameDomain
  by_cases disabled : f.catalog.role = .noUserCalls <;> simp [disabled, and_assoc, and_left_comm, and_comm]

theorem effect_meaning (calls : Calls) (text : Source) (c : Predicate.Native.Context) (f : Frame)
    (v : FullResult) (mode : ArrayReadMode) :
    Helper.effect.body.holds calls text c f v ↔ (effectInputs c f text mode).validReads v.reads := Iff.rfl

/-- Includes failure at cursor zero, a missing watch, every catalogue role
and the watched state bit at the physical private-state index. -/
theorem Checked.result_effect {tokens} (source : Checked tokens) (calls : Calls) (text : Source)
    (c : Predicate.Native.Context) (f : Frame) (v : FullResult) (mode : ArrayReadMode)
    (effect : calls.effect f.catalog f.watch v.reads ↔ Helper.effect.body.holds calls text c f v) :
    expressionDeclaration Helper.result.name tokens = some (Helper.result.body.tokens, Helper.result.aspects) ∧
    (Helper.result.body.holds calls text c f v ↔ effectResult (effectInputs c f text mode) v) :=
  ⟨source.expression .result, and_congr (effect.trans (effect_meaning calls text c f v mode)) Iff.rfl⟩

end Silver.ScalarExpression.Native.OutputReader.Contracts.Policy
