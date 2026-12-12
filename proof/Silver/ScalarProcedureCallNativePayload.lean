module

public import Silver.ScalarProcedureCallNativeFormals
public import Silver.ScalarCallNativeInputMeaning
public import Silver.PredicateProcedureTargetMeaning
public import Silver.ApplicationPackageTypes

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings ScalarReadEffects ApplicationPackages SourceBridge

/-- Every ordinary and watched actual is read against this original call site.
Only the cursor, selected formal, and watch change between the actuals. -/
structure Site where
  text : Text
  ctx : ParseContext
  catalog : Visibility.Catalog
  locals : ProcedureBindings.Metadata
  before : ApplicationScan

abbrev ReadInput := ParseContext → Nat → ActiveFlow → Visibility.Catalog → FunctionBindings.Formal →
  NativeInput.Policy → ArrayBindings.Initials → NativeInput.Result

structure Actual where
  first : Nat := 0
  after : Nat := 0
  target : ProcedureActualResult := {}
  object : WatchedObject := none
  state : Nat := 0
  reads : StateSet := emptyStateSet
  watchedObject : Bool := false
  queriesValidity : Bool := false
  directCallees : RoutineSet := emptyRoutineSet
  deriving DecidableEq, Repr

def watched (ctx : ParseContext) (a : ProcedureActualResult) : WatchedObject :=
  if a.after = 0 then none
  else if a.scalar ≠ 0 then
    let cell := ScalarExpression.binding ctx.scalarNames a.scalar
    some (⟨cell.first, cell.after⟩, .integer)
  else if a.flag ≠ 0 then
    let cell := BooleanBindings.binding ctx.booleanNames a.flag
    some (⟨cell.first, cell.after⟩, .boolean)
  else none

def Site.input (s : Site) (read : ReadInput) (p : Nat) (f : ProcedureBindings.Formal)
    (policy : NativeInput.Policy) : NativeInput.Result :=
  read s.ctx p s.before.scan.facts s.catalog (procedureInputFormal f) policy []

def Site.target (s : Site) (p : Nat) (f : ProcedureBindings.Formal) : ProcedureActualResult :=
  procedureTargetActual s.text.bytes s.ctx p s.before.scan.facts f

def Site.privateId (s : Site) (o : WatchedObject) : Nat :=
  if s.catalog.role = .main ∨ s.catalog.role = .packageRoutine then privateStateOf s.catalog.library o else 0

def ownReads (id : Nat) (mode : ProcedureBindings.Mode) : StateSet :=
  if id ≠ 0 ∧ mode = .inputOutput then emptyStateSet.set (id - 1) true else emptyStateSet

def Actual.ofInput (first : Nat) (value : NativeInput.Result) : Actual where
  first
  after := value.after
  reads := value.reads.stateReads
  watchedObject := value.reads.watchedObject
  queriesValidity := value.reads.queriesValidity
  directCallees := value.reads.directCallees

inductive PayloadArm | expression | writable

def PayloadArm.eval (s : Site) (read : ReadInput) (p : Nat) (f : ProcedureBindings.Formal) : PayloadArm → Actual
  | .expression =>
    let value := s.input read p f NativeInput.ordinary
    if value.after = 0 then {} else
      Actual.ofInput p value
  | .writable =>
    let t := s.target p f
    let o := watched s.ctx t
    if o.isNone then {} else
      let state := s.privateId o
      ⟨p, t.after, t, o, state, ownReads state f.mode, false, false, emptyRoutineSet⟩

def PayloadArm.render : PayloadArm → List String
  | .expression => expectedTokens "declare Value : constant Input_Result := Read_Function_Input (Text, Context, Position, Facts, Catalog, Input_Formal (Parameter), Ordinary_Input, Array_Bindings.Empty_Values); begin return (if Value.After = 0 then (others => <>) else (First => Position, After => Value.After, Reads => Value.Reads, others => <>)); end;"
  | .writable => expectedTokens "Target := Procedure_Target_Actual (Text, Context, Position, Facts, Parameter); Object := Writable_Identity (Context, Target); if not Object.Present then return (others => <>); end if; if Catalog.Role in Main_Unit | Package_Routine then State := Scalar_Expressions.Private_State_Of (Catalog.Library_Info, Object); end if; if State /= 0 and then Parameter.Mode = Procedures.Input_Output then Reads.State_Reads (State) := True; end if; return (Position, Target.After, Target, Object, State, Reads);"

structure PayloadBody where
  input : PayloadArm
  target : PayloadArm

def payloadBody : PayloadBody := ⟨.expression, .writable⟩

def PayloadBody.eval (b : PayloadBody) (s : Site) (read : ReadInput) (p : Nat) (f : ProcedureBindings.Formal) : Actual :=
  if f.mode = .input then b.input.eval s read p f else b.target.eval s read p f

def PayloadBody.render (b : PayloadBody) : List String :=
  expectedTokens "Target : Procedure_Actual_Result; Object : Watched_Object; State : Packages.State_Id := 0; Reads : Scalar_Expressions.Read_Effect := Scalar_Expressions.No_Reads; begin if Parameter.Mode = Procedures.Input then" ++
  b.input.render ++ expectedTokens "end if;" ++ b.target.render ++ expectedTokens "end Procedure_Payload;"

theorem input_rows {s read p f} (input : f.mode = .input) (present : (payloadBody.eval s read p f).after ≠ 0) :
    let value := s.input read p f NativeInput.ordinary
    value.after ≠ 0 ∧ payloadBody.eval s read p f = Actual.ofInput p value := by
  simp only [PayloadBody.eval, input, ↓reduceIte, payloadBody, PayloadArm.eval] at present ⊢
  split at present
  · exact False.elim (present rfl)
  · rename_i accepted
    exact ⟨accepted, ite_eq_right accepted⟩

theorem writable_row {s read p f} (writable : f.mode ≠ .input) (present : (payloadBody.eval s read p f).after ≠ 0) :
    let t := s.target p f
    let o := watched s.ctx t
    let state := s.privateId o
    t.after ≠ 0 ∧ o.isSome = true ∧
      payloadBody.eval s read p f = ⟨p, t.after, t, o, state, ownReads state f.mode, false, false, emptyRoutineSet⟩ := by
  simp only [PayloadBody.eval, writable, ↓reduceIte, payloadBody, PayloadArm.eval] at present ⊢
  split at present
  · exact False.elim (present rfl)
  · rename_i has
    rw [ite_eq_right has]
    exact ⟨present, by cases h : watched s.ctx (s.target p f) <;> simp_all, rfl⟩

/-- The same writable row supplies the checked copy-out target, the incoming
copy-in check for an in-out formal, and the actual declared-bounds update. -/
theorem writable_meaning {s read p f} (writable : f.mode ≠ .input) (present : (payloadBody.eval s read p f).after ≠ 0)
    (ready : ScalarMetadata.BaseReady s.ctx.scalarNames s.ctx.declarationCount)
    (booleans : s.ctx.booleanNames.length ≤ BooleanBindings.maxBindings)
    (count : s.before.scan.facts.count = s.ctx.scalarNames.length) (body : s.ctx.elaborating = false)
    (bounds : f.bounds.Bounded) :
    ProcedureTargetMeaning s.ctx s.before.scan.facts f (payloadBody.eval s read p f).target := by
  obtain ⟨positive, _, same⟩ := writable_row writable present
  rw [same]
  exact procedureTargetActual_meaning ready booleans count body bounds positive

/-- Keep the three native alias mechanisms distinct, particularly the ordinary
read of a non-private writable declaration under a nonempty declaration watch. -/
inductive SiblingArm | object | privateState | replay

def SiblingArm.eval (s : Site) (read : ReadInput) (w a : Actual) (f : ProcedureBindings.Formal) : SiblingArm → Bool
  | .object => decide (w.object ≠ a.object)
  | .privateState => !(a.reads.get w.state)
  | .replay =>
    let value := s.input read a.first f {NativeInput.ordinary with watch := w.object}
    decide (a.after ≠ 0 ∧ value.after = a.after) && !value.reads.watchedObject

def SiblingArm.render : SiblingArm → List String
  | .object => expectedTokens "return Writable.Object /= Sibling.Object;"
  | .privateState => expectedTokens "return not Sibling.Reads.State_Reads (Writable.State);"
  | .replay => expectedTokens "declare Value : constant Input_Result := Read_Function_Input (Text, Context, Sibling.First, Facts, Catalog, Input_Formal (Parameter), (Ordinary_Input with delta Watch => Writable.Object), Array_Bindings.Empty_Values); begin return Sibling.After /= 0 and then Value.After = Sibling.After and then not Value.Reads.Watched_Object; end;"

structure SiblingBody where
  direct : SiblingArm
  privateState : SiblingArm
  replay : SiblingArm

def siblingBody : SiblingBody := ⟨.object, .privateState, .replay⟩

def SiblingBody.eval (b : SiblingBody) (s : Site) (read : ReadInput) (w a : Actual) (f : ProcedureBindings.Formal) : Bool :=
  if a.object.isSome then b.direct.eval s read w a f
  else if w.state ≠ 0 then b.privateState.eval s read w a f
  else b.replay.eval s read w a f

def SiblingBody.render (b : SiblingBody) :=
  expectedTokens "begin if Sibling.Object.Present then" ++ b.direct.render ++
  expectedTokens "elsif Writable.State /= 0 then" ++ b.privateState.render ++ expectedTokens "end if;" ++
  b.replay.render ++ expectedTokens "end Sibling_Disjoint;"

theorem sibling_guards (s : Site) (read : ReadInput) (w a : Actual) (f : ProcedureBindings.Formal) :
    siblingBody.eval s read w a f = true ↔
      (if a.object.isSome then w.object ≠ a.object
       else if w.state ≠ 0 then a.reads.get w.state = false
       else let value := s.input read a.first f {NativeInput.ordinary with watch := w.object}
            a.after ≠ 0 ∧ value.after = a.after ∧ value.reads.watchedObject = false) := by
  unfold SiblingBody.eval
  split <;> simp [siblingBody, SiblingArm.eval, *, and_assoc] <;> split <;> simp [SiblingArm.eval, *, and_assoc]

def payloadHeader := expectedTokens "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Catalog : Function_Catalog; Parameter : Procedures.Formal) return Checked_Actual"
def siblingHeader := expectedTokens "(Text : String; Context : Body_Context; Facts : Scalar_Flow; Catalog : Function_Catalog; Writable, Sibling : Checked_Actual; Parameter : Procedures.Formal) return Boolean"

structure PayloadChecked (tokens : List String) : Prop where
  declaration : functionHeader "procedure_payload" ";" tokens = some (payloadHeader ++ expectedTokens
    "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog), Post => (Procedure_Payload'Result.After = 0 or else (Procedure_Payload'Result.First = Position and then Procedure_Payload'Result.After in Position + 1 .. Text'Last + 1 and then Procedure_Payload'Result.Object.Present = (Parameter.Mode /= Procedures.Input))) and then Procedure_Payload'Result.Target.Scalar <= Context.Scalar_Names.Count and then Procedure_Payload'Result.Target.Flag <= Context.Boolean_Names.Count and then Procedure_Payload'Result.State <= Catalog.Library_Info.State_Count and then Packages.Within (Procedure_Payload'Result.Reads.State_Reads, Catalog.Library_Info.State_Count)")
  header : functionHeader "procedure_payload" "is" tokens = some payloadHeader
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "procedure_payload" tokens = some payloadBody.render

structure SiblingChecked (tokens : List String) : Prop where
  declaration : functionHeader "sibling_disjoint" ";" tokens = some (siblingHeader ++ expectedTokens
    "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Context (Text, Context) and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog) and then Writable.Object.Present and then Sibling.First <= Text'Last + 1")
  header : functionHeader "sibling_disjoint" "is" tokens = some siblingHeader
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "sibling_disjoint" tokens = some siblingBody.render

structure IdentityChecked (tokens : List String) : Prop where
  header : functionHeader "writable_identity" "is" tokens = some (expectedTokens "(Context : Body_Context; Actual : Procedure_Actual_Result) return Watched_Object")
  body : expressionDeclaration "writable_identity" tokens = some (expectedTokens
    "if Actual.After = 0 then No_Watched_Object elsif Actual.Scalar /= 0 then (True, (Context.Scalar_Names.Items (Actual.Scalar).First, Context.Scalar_Names.Items (Actual.Scalar).After), Functions.Integer_Kind) elsif Actual.Flag /= 0 then (True, (Context.Boolean_Names.Items (Actual.Flag).First, Context.Boolean_Names.Items (Actual.Flag).After), Functions.Boolean_Kind) else No_Watched_Object",
    expectedTokens "with Global => null, Pre => Actual.Scalar <= Context.Scalar_Names.Count and then Actual.Flag <= Context.Boolean_Names.Count")

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
