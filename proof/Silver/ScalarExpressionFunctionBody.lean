module

public import Silver.ScalarCallMixedExecution
public import Silver.ScalarCallMixedBooleanExecution
public import Silver.ScalarInitializerEntries

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions
open Occurrence Packages

/-- Both source body forms read a scalar return with the previously declared
result domain. The checked operand retains its original occurrence table. -/
inductive Result where
  | integer (checked : Mixed.CheckedInteger)
  | boolean (checked : Mixed.CheckedBoolean)

def Result.after : Result → Nat
  | .integer checked => checked.original.after
  | .boolean checked => checked.original.after

def Result.evaluate (caller : Caller) (bodies : Bodies) (state : State) : Result → Option Value
  | .integer checked => (checked.evaluate caller bodies state).map Value.integer
  | .boolean checked => (checked.evaluate caller bodies state).map Value.boolean

structure Readers (text : Source) where
  integer : Mixed.Grammar text IntegerOperand
  boolean : Mixed.Grammar text BooleanOperand

structure Readers.Original {file : OriginalFile} (readers : Readers file.prefixBytes) (caller : Caller) : Prop where
  integer : readers.integer.Original caller ExpressionActual.integer
  boolean : readers.boolean.Original caller ExpressionActual.boolean

def readResult (readers : Readers text) (caller : Caller) (bodies : Bodies)
    (position : Nat) (flow : Predicate.Flow) (domain : ScalarType) : Option Result :=
  if position = 0 then none else
  match domain with
  | .integer target => do
    let checked ← Mixed.checkInteger readers.integer caller bodies position flow
    if checked.bounds.isEmpty = false ∧ checked.bounds.included target = true
      then some (.integer checked) else none
  | .boolean => (Mixed.checkBoolean readers.boolean caller bodies position flow).map Result.boolean
  | .array _ => none

def Result.OriginalAt {file : OriginalFile} (readers : Readers file.prefixBytes)
    (caller : Caller) (position : Nat) : Result → Prop
  | .integer checked => readers.integer.At position checked.original ∧
      Mixed.Facts file caller ExpressionActual.integer position checked.original
  | .boolean checked => readers.boolean.At position checked.original ∧
      Mixed.Facts file caller ExpressionActual.boolean position checked.original

theorem readResult_sound {file : OriginalFile} {readers : Readers file.prefixBytes}
    {caller : Caller} {static reached : Bodies} {position flow domain result}
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1)
    (original : readers.Original caller) (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ incoming, body.Sound (caller.Allows incoming))
    (accepted : readResult readers caller static position flow domain = some result)
    {state} (allowed : caller.Allows flow state) :
    result.OriginalAt readers caller position ∧
      ∃ value, result.evaluate caller reached state = some value ∧ domain.Contains value := by
  unfold readResult at accepted
  split at accepted
  · contradiction
  · cases domain with
    | array _ => contradiction
    | integer target =>
      obtain ⟨checked, parsed, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      split at accepted
      · rename_i fit
        cases accepted
        obtain ⟨read, source, value, evaluation, contains⟩ :=
          Mixed.checkedInteger_sound started bounded original.integer same safe parsed allowed
        exact ⟨⟨read, source⟩, .integer value, by simp [Result.evaluate, evaluation],
          Integer.Interval.included_sound fit.2 contains⟩
      · contradiction
    | boolean =>
      obtain ⟨checked, parsed, rfl⟩ := Option.map_eq_some_iff.mp accepted
      obtain ⟨read, source, value, evaluation, _⟩ :=
        Mixed.checkedBoolean_sound started bounded original.boolean same safe parsed allowed
      exact ⟨⟨read, source⟩, .boolean value, by simp [Result.evaluate, evaluation], trivial⟩

/-- An expression function with no local declarations binds each invocation's
actuals into fresh storage. Named array formals use their existing copy layout. -/
def localFrame (formals : List ScalarType) (arguments : List Value) : Frame :=
  bindArguments 0 0 formals arguments
    ⟨bindArrayArguments 1 formals arguments Integer.emptyStore, Boolean.emptyStore⟩

def localCaller (formals : List ScalarType) : Caller :=
  ⟨false, Bindings.emptyShape, parameterAnalysis 0 formals (arrayAnalysis 1 formals .empty),
    parameterBooleans 0 formals {}, fun _ => True, false⟩

def localFlow (formals : List ScalarType) : Predicate.Flow :=
  ⟨entryContext, (localCaller formals).analysis.declared⟩

theorem localFrame_allows {formals : List ScalarType} {arguments : List Value}
    (fits : ArgumentsFit formals arguments) :
    (localCaller formals).Allows (localFlow formals) (scalarState (localFrame formals arguments)) := by
  refine ⟨trivial, Bindings.empty_fits [], false, entryContext_allows false, ?_⟩
  change Integer.Fits (parameterAnalysis 0 formals (arrayAnalysis 1 formals .empty)).declared
    (localFrame formals arguments).integers
  rw [parameterAnalysis_declared]
  exact bindArguments_fits fits 0 0 _ _ (bindArrayArguments_fits fits 1 .empty _
    (Integer.empty_fits Integer.emptyStore))

def localBody (first : Nat) (signature : Signature) (result : Result) (earlier : Bodies) : Body where
  firstFormal := first
  signature := signature
  execute := fun _ arguments => result.evaluate (localCaller signature.formals) earlier
    (scalarState (localFrame signature.formals arguments))

theorem localBody_sound {file : OriginalFile} {readers : Readers file.prefixBytes}
    {static reached : Bodies} {position signature result} (first : Nat)
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1)
    (original : readers.Original (localCaller signature.formals))
    (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ allowed, body.Sound allowed)
    (accepted : readResult readers (localCaller signature.formals) static position
      (localFlow signature.formals) signature.result = some result)
    (entry : State → Prop) : (localBody first signature result reached).Sound entry := by
  intro _ _ arguments fitting
  exact (readResult_sound started bounded original same
    (fun id body present flow => safe id body present _) accepted (localFrame_allows fitting)).2

/-- Package function identity and signature are fixed at declaration; its
execution uses the private store reached at this particular invocation. -/
structure PackageFunction where
  firstFormal : Nat
  signature : Signature
  reads : List Packages.Cell
  run : Frame → List Value → Option Value

def PackageFunction.atFrame (f : PackageFunction) (globals : Frame) : Body :=
  ⟨f.firstFormal, f.signature, fun _ => f.run globals⟩

/-- Both lists are in source declaration order. A package procedure occupies
its native routine slot but supplies no callable scalar result. -/
structure Prefix where
  locals : List Body := []
  routines : List (Option PackageFunction) := []

def Prefix.bodies (p : Prefix) (globals : Frame) : Bodies
  | .localFunction id => match id with
    | 0 => none
    | i + 1 => p.locals[i]?
  | .packageFunction id => match id with
    | 0 => none
    | i + 1 => (p.routines[i]?.join).map (·.atFrame globals)

def Prefix.closed (p : Prefix) : Bodies := Initializers.closedBodies p.bodies Initializers.emptyFrame

def CallerIndependent (b : Body) : Prop :=
  ∀ first second inputs, b.execute first inputs = b.execute second inputs

def PackageFunction.LocalOn (f : PackageFunction) (schema : StateSchema) : Prop :=
  ∀ first second, schema.Fits first → schema.Fits second → ∀ inputs, ArgumentsFit f.signature.formals inputs →
    EqualOn f.reads first second → f.run first inputs = f.run second inputs

/-- An ordinary function already checked by the package library keeps its
native ordinal and reads the globals of each invocation. -/
def PackageFunction.ofLibrary (library : RoutineLibrary) (first id : Nat) (signature : Signature)
    (effects : Effects) : PackageFunction :=
  ⟨first, signature, effects.reads, fun globals inputs => some (library.environment.functions id globals inputs)⟩

theorem PackageFunction.ofLibrary_valid {library : RoutineLibrary} {schema : StateSchema} {id : Nat}
    {signature : Signature} {effects : Effects} (first : Nat)
    (typed : library.environment.Typed schema) (locality : library.environment.LocalOn library.effects)
    (selected : lookupRoutine library.effects id = some ⟨.function signature, effects⟩)
    (readonly : effects.writes = []) :
    let f := PackageFunction.ofLibrary library first id signature effects
    (∀ frame, schema.Fits frame → ∀ allowed, (f.atFrame frame).Sound allowed) ∧ f.LocalOn schema := by
  have mapped : (lookupRoutine library.effects id).map RoutineEffects.signature =
      lookupRoutine library.environment.signatures id := by
    rw [locality.footprints.1]
    cases id with
    | zero => rfl
    | succ i =>
      change (library.effects[i]?).map RoutineEffects.signature = (library.effects.map RoutineEffects.signature)[i]?
      rw [List.getElem?_map]
  have declared : lookupRoutine library.environment.signatures id = some (.function signature) := by
    rw [← mapped, selected]
    rfl
  constructor
  · intro frame fits _ _ _ inputs actuals
    exact ⟨_, rfl, typed.functions id signature declared frame fits inputs actuals⟩
  · intro left right _ _ inputs _ same
    apply congrArg some
    apply Eq.symm
    apply locality.functions id ⟨.function signature, effects⟩ selected left right inputs
    change EqualOn (effects.reads ++ effects.writes) left right
    change EqualOn effects.reads left right at same
    simpa only [readonly, List.append_nil] using same

/-- The package library uses one-based native routine identifiers. Closed local
functions and missing routine slots have no captured package cells. -/
def Prefix.reads (p : Prefix) : Callee → List Packages.Cell
  | .localFunction _ | .packageFunction 0 => []
  | .packageFunction (i + 1) => (p.routines[i]?.join.map PackageFunction.reads).getD []

structure Prefix.Valid (p : Prefix) (schema : StateSchema) : Prop where
  localBodies : ∀ b ∈ p.locals, ∀ allowed, b.Sound allowed
  packageBodies : ∀ f, some f ∈ p.routines → ∀ frame, schema.Fits frame → ∀ allowed, (f.atFrame frame).Sound allowed
  localIndependent : ∀ b ∈ p.locals, CallerIndependent b
  packageLocalOn : ∀ f, some f ∈ p.routines → f.LocalOn schema

theorem Prefix.empty_valid (schema : StateSchema) : ({} : Prefix).Valid schema :=
  ⟨by simp, by simp, by simp, by simp⟩

theorem Prefix.bodies_declarations (p : Prefix) (left right : Frame) :
    SameDeclarations (p.bodies left) (p.bodies right) := by
  rintro (i | i)
  · cases i <;> rfl
  · cases i with
    | zero => rfl
    | succ i =>
      cases h : p.routines[i]?.join <;> simp [bodies, h, PackageFunction.atFrame, Body.declaration]

/-- Identical actual values give identical results across enclosing caller states.
For a package call only the cells read by that declaration must agree. -/
theorem Prefix.bodies_agree {p : Prefix} {schema : StateSchema} (valid : p.Valid schema)
    {first second : Frame} (firstFits : schema.Fits first) (secondFits : schema.Fits second)
    {id : Callee} {body : Body} (selected : p.bodies first id = some body)
    (same : EqualOn (p.reads id) first second) (left right : State) {inputs : List Value}
    (fit : ArgumentsFit body.signature.formals inputs) :
    ∃ other, p.bodies second id = some other ∧ body.execute left inputs = other.execute right inputs := by
  cases id with
  | localFunction i =>
    cases i with
    | zero => cases selected
    | succ i =>
      change p.locals[i]? = some body at selected
      exact ⟨body, selected, valid.localIndependent body (List.mem_of_getElem? selected) left right inputs⟩
  | packageFunction i =>
    cases i with
    | zero => cases selected
    | succ i =>
      change p.routines[i]?.join.map (·.atFrame first) = some body at selected
      obtain ⟨f, stored, rfl⟩ := Option.map_eq_some_iff.mp selected
      cases slot : p.routines[i]? with
      | none => simp [slot] at stored
      | some entry =>
        have found : entry = some f := by simpa [slot] using stored
        have position := slot.trans (congrArg some found)
        refine ⟨f.atFrame second, ?_, ?_⟩
        · simp [bodies, position]
        · apply valid.packageLocalOn f (List.mem_of_getElem? position) first second firstFits secondFits inputs fit
          simpa [reads, position] using same

theorem Prefix.closed_sound {p : Prefix} {schema : StateSchema} (valid : p.Valid schema)
    {id b} (found : p.closed id = some b) (allowed : State → Prop) : b.Sound allowed := by
  cases id with
  | packageFunction => cases found
  | localFunction i =>
    cases i with
    | zero => cases found
    | succ i => exact valid.localBodies b (List.mem_of_getElem? (by exact found)) allowed

theorem Prefix.ready {p : Prefix} {schema : StateSchema} (valid : p.Valid schema) :
    Initializers.EarlierBodiesReady schema p.bodies := by
  refine ⟨p.bodies_declarations, ?_⟩
  intro frame fits id b found allowed
  cases id with
  | localFunction i =>
    cases i with
    | zero => cases found
    | succ i => exact closed_sound valid (id := .localFunction (i + 1)) found allowed
  | packageFunction i =>
    cases i with
    | zero => cases found
    | succ i =>
      change (p.routines[i]?.join).map (·.atFrame frame) = some b at found
      obtain ⟨f, selected, rfl⟩ := Option.map_eq_some_iff.mp found
      cases slot : p.routines[i]? with
      | none => simp [slot] at selected
      | some entry =>
        have same : entry = some f := by simpa [slot] using selected
        exact valid.packageBodies f (List.mem_of_getElem? (slot.trans (congrArg some same))) frame fits allowed

def Prefix.appendLocal (p : Prefix) (body : Body) : Prefix :=
  {p with locals := p.locals ++ [body]}

theorem Prefix.appendLocal_valid {p : Prefix} {schema : StateSchema} {body : Body} (valid : p.Valid schema)
    (checked : ∀ allowed, body.Sound allowed) (closed : CallerIndependent body) : (p.appendLocal body).Valid schema := by
  refine ⟨?_, valid.packageBodies, ?_, valid.packageLocalOn⟩
  · intro b member
    rcases List.mem_append.mp member with old | added
    · exact valid.localBodies b old
    · simpa only [List.mem_singleton.mp added] using checked
  · intro b member
    rcases List.mem_append.mp member with old | added
    · exact valid.localIndependent b old
    · simpa only [List.mem_singleton.mp added] using closed

theorem Prefix.appendLocal_new (p : Prefix) (body : Body) (globals : Frame) :
    (p.appendLocal body).bodies globals (.localFunction (p.locals.length + 1)) = some body := by
  simp [bodies, appendLocal]

theorem Prefix.appendLocal_old {p : Prefix} {i : Nat} {previous : Body} (body : Body) (globals : Frame)
    (selected : p.bodies globals (.localFunction i) = some previous) :
    (p.appendLocal body).bodies globals (.localFunction i) = some previous := by
  cases i with
  | zero => cases selected
  | succ i =>
    change p.locals[i]? = some previous at selected
    change (p.locals ++ [body])[i]? = some previous
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp selected).1, selected]

end Silver.ScalarFunctions.ExpressionFunctions
