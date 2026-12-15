module

public import Silver.ProtectedOperationNative
public import Silver.ScalarCallFunctionFormalsNative

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Resolution
open PackageBindings ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Visibility
open ScalarFunctions.Occurrence.Mixed.FunctionHeadNative (validHead)

theorem Selected.slot {scope text ctx position kind identity after}
    (selected : Selected scope text ctx position kind identity after) :
    0 < identity ∧ identity ≤ scope.library.completed ∧ identity ≤ scope.library.protectedRoutineCount ∧
      (scope.library.routineAt identity).kind = kind ∧ (scope.role = .main ∨ scope.role = .packageRoutine) := by
  obtain ⟨_, _, name, route, _, _, lower, upper, found, _⟩ := selected.head
  have slot : identity ≤ min scope.library.completed scope.library.protectedRoutineCount := by
    change identity < 1 + min scope.library.completed scope.library.protectedRoutineCount at upper
    omega
  have rightKind := (Bool.and_eq_true_iff.mp found).1
  exact ⟨lower, Nat.le_trans slot (Nat.min_le_left ..), Nat.le_trans slot (Nat.min_le_right ..),
    of_decide_eq_true rightKind, route.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩

/-- Advance, the complete physical extent and its public signature follow from
exactly the row returned by the ascending bounded resolver. -/
theorem Selected.bounds {scope text ctx position kind identity after}
    (selected : Selected scope text ctx position kind identity after) (bound : position ≤ text.bytes.length + 1) :
    0 < identity ∧ identity ≤ scope.library.completed ∧ identity ≤ scope.library.protectedRoutineCount ∧
    (scope.library.routineAt identity).kind = kind ∧ (scope.role = .main ∨ scope.role = .packageRoutine) ∧
    position < after ∧ after ≤ text.bytes.length + 1 := by
  obtain ⟨hasName, _, name, route, rfl, advanced, _⟩ := selected.head
  obtain ⟨positive, active, member, rightKind, role⟩ := selected.slot
  refine ⟨positive, active, member, rightKind, role, advanced, ?_⟩
  rcases route with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact QualifiedNames.nameAfter_bounds _ _
  · exact (QualifiedNames.read_success _ _ bound hasName).2.2.2

namespace GetterHead
open ScalarFunctions.Occurrence.Mixed
open SourceBridge (expectedTokens)

inductive Selector | ordinary | singleton

/-- The ordinary resolver retains the extra mask. Protected_Operation_At
separately checks the outer qualifier against the actual source context. -/
def Selector.eval (text : Text) (ctx : Predicate.ParseContext) (catalog : Catalog) (position : Nat)
    (mask : NameSpan) : Selector → FunctionHeadNative.Head
  | .ordinary => FunctionHeadNative.resolver.eval text ctx catalog position mask
  | .singleton => (Native.reader.eval catalog text ctx position .function).map fun (id, after) => (.packageFunction id, after)

def Selector.render : Selector → List String
  | .ordinary => expectedTokens "return Resolve_Function (Text, Context, Catalog, Position, Mask);"
  | .singleton => expectedTokens "Ref := Protected_Operation_At (Text, Context, Catalog, Position, Packages.Function_Routine); return (if Ref.Id = 0 then No_Function_Head else (Library_Function, Ref.After, Ref.Id));"

structure Body where
  ordinary : Selector
  getter : Selector

def implementation : Body := ⟨.ordinary, .singleton⟩

def Body.eval (body : Body) (text : Text) (ctx : Predicate.ParseContext) (catalog : Catalog)
    (position : Nat) (mask : NameSpan) (protectedGetter : Bool) : FunctionHeadNative.Head :=
  if !protectedGetter then body.ordinary.eval text ctx catalog position mask else body.getter.eval text ctx catalog position mask

def Body.render (body : Body) : List String :=
  expectedTokens "Ref : Protected_Reference; begin if not Protected_Getter then" ++ body.ordinary.render ++
  expectedTokens "end if;" ++ body.getter.render ++ expectedTokens "end Call_Function_Head;"

theorem ordinary (text ctx catalog position mask) : implementation.eval text ctx catalog position mask false =
    Visibility.readHead text ctx catalog mask position := FunctionHeadNative.resolution_equation ..

theorem getter_iff {text ctx catalog position mask callee after} :
    implementation.eval text ctx catalog position mask true = some (callee, after) ↔
    ∃ id, callee = .packageFunction id ∧ Selected catalog text ctx position .function id after := by
  change Option.map _ _ = _ ↔ _
  constructor
  · intro result
    obtain ⟨⟨id, stop⟩, source, same⟩ := Option.map_eq_some_iff.mp result
    cases same
    exact ⟨id, rfl, Native.reader_iff.mp source⟩
  · rintro ⟨id, rfl, source⟩
    exact Option.map_eq_some_iff.mpr ⟨(id, after), Native.reader_iff.mpr source, rfl⟩

theorem selected_post {text ctx catalog position mask callee after}
    (bound : position ≤ text.bytes.length + 1) {flag : Bool}
    (read : implementation.eval text ctx catalog position mask flag = some (callee, after)) :
    position < after ∧ after ≤ text.bytes.length + 1 ∧ validHead catalog (some (callee, after)) = true := by
  cases flag with
  | false => exact FunctionHeadNative.resolve_post bound read
  | true =>
    obtain ⟨id, rfl, source⟩ := getter_iff.mp read
    obtain ⟨_, active, _, kind, role, advances, extent⟩ := source.bounds bound
    exact ⟨advances, extent, decide_eq_true ⟨role, active, kind⟩⟩

def signature := expectedTokens "(Text : String; Context : Body_Context; Catalog : Function_Catalog; Position : Literal_Position; Mask : Packages.Name_Span; Protected_Getter : Boolean) return Function_Head"

def contract := expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog), Post => (if Call_Function_Head'Result.Origin = No_Function then Call_Function_Head'Result.After = 0 else Valid_Function_Head (Catalog, Call_Function_Head'Result) and then Call_Function_Head'Result.After in Position + 1 .. Text'Last + 1) and then (if not Protected_Getter then Call_Function_Head'Result = Resolve_Function (Text, Context, Catalog, Position, Mask))"

structure Checked (tokens : List String) : Prop where
  header : SourceBridge.functionHeader "call_function_head" "is" tokens = some (signature ++ contract)
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "call_function_head" tokens = some implementation.render

end GetterHead
end Silver.Packages.ProtectedObjects.Resolution
