module

public import Silver.ProtectedGetterHead
public import Silver.ScalarCallSourceFormals
public import Silver.ComposeBooleanDeclarationSource
public import Silver.ProcedureMetadataSemantics
public import Silver.PackageInterfaces

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open PackageBindings Predicate SourceBridge
open Packages.ProtectedObjects

inductive Identity | localProcedure (id : Nat) | libraryProcedure (id : Nat)
  deriving DecidableEq, Repr

abbrev Head := Option (Identity × Nat)

inductive Lookup | localTable | libraryTable

def Lookup.eval (text : Text) (catalog : Visibility.Catalog) (locals : ProcedureBindings.Metadata)
    (ref : QualifiedNames.Reference) : Lookup → Head
  | .localTable =>
    let id := ProcedureBindings.lookup text.bytes locals ref.first ref.after
    if id = 0 then none else some (.localProcedure id, ref.after)
  | .libraryTable =>
    let id := lookupRoutine text catalog.library (Visibility.member ref) true
    if id = 0 ∨ id ≤ catalog.library.protectedRoutineCount ∨ (catalog.library.routineAt id).kind ≠ .procedure then none
    else some (.libraryProcedure id, ref.after)

def Lookup.render : Lookup → List String
  | .localTable => expectedTokens "Local := Procedures.Lookup (Text, Locals, Name.First, Name.After); return (if Local = 0 then No_Procedure_Head else (Local_Procedure, Ref.After, Local));"
  | .libraryTable => expectedTokens "Library := Packages.Lookup_Routine (Text, Catalog.Library_Info, Name); if Library = 0 or else Library <= Catalog.Library_Info.Protected_Routine_Count or else Catalog.Library_Info.Routines (Library).Kind /= Packages.Procedure_Routine then return No_Procedure_Head; end if; return (Library_Procedure, Ref.After, Library);"

structure Resolver where
  bareLocal : Lookup
  library : Lookup

def resolver : Resolver := ⟨.localTable, .libraryTable⟩

def Resolver.ordinary (r : Resolver) (text : Text) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (locals : ProcedureBindings.Metadata) (p : Nat) : Head :=
  let ref := QualifiedNames.read text.bytes p
  let clear := fun name => !Visibility.hidden text ctx catalog name {}
  if ref.after = 0 ∨ catalog.role = .noUserCalls ∨ catalog.role = .protectedAction then none
  else if ref.qualifierFirst = 0 then
    if !clear (Visibility.member ref) then none
    else if catalog.role = .main ∨ catalog.role = .closedLocal then r.bareLocal.eval text catalog locals ref
    else r.library.eval text catalog locals ref
  else if catalog.role ≠ .main ∨
      sameName text (Visibility.qualifier ref) ⟨catalog.library.nameFirst, catalog.library.nameAfter⟩ = false ∨
      !clear (Visibility.qualifier ref) then none
  else r.library.eval text catalog locals ref

def Resolver.eval (r : Resolver) (text : Text) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (locals : ProcedureBindings.Metadata) (p : Nat) : Head :=
  if (QualifiedNames.read text.bytes p).after = 0 ∨ catalog.role = .noUserCalls ∨ catalog.role = .protectedAction then none
  else match Resolution.Native.reader.eval catalog text ctx p .procedure with
    | some (id, after) => some (.libraryProcedure id, after)
    | none => r.ordinary text ctx catalog locals p

def Resolver.render (r : Resolver) : List String :=
  expectedTokens "Ref : constant Scalar_Expressions.Name_Reference := Scalar_Expressions.Read_Reference (Text, Position); Name : constant Packages.Name_Span := (Ref.First, Ref.After); Qualifier : constant Packages.Name_Span := (Ref.Qualifier_First, Ref.Qualifier_After); Local : Procedures.Procedure_Count; Library : Packages.Routine_Count_Type; Protected_Op : Protected_Reference; begin" ++
  expectedTokens "if Ref.After = 0 or else Catalog.Role in No_User_Calls | Protected_Action then return No_Procedure_Head; end if; Protected_Op := Protected_Operation_At (Text, Context, Catalog, Position, Packages.Procedure_Routine); if Protected_Op.Id /= 0 then return (Library_Procedure, Protected_Op.After, Protected_Op.Id); end if; if Ref.Qualifier_First = 0 then if Head_Hidden (Text, Context, Catalog, Name, Packages.No_Name) then return No_Procedure_Head; end if; if Catalog.Role in Main_Unit | Closed_Local then" ++
  r.bareLocal.render ++ expectedTokens "end if; elsif Catalog.Role /= Main_Unit or else not Packages.Same_Name (Text, Qualifier, (Catalog.Library_Info.Name_First, Catalog.Library_Info.Name_After)) or else Head_Hidden (Text, Context, Catalog, Qualifier, Packages.No_Name) then return No_Procedure_Head; end if;" ++
  r.library.render ++ expectedTokens "end Resolve_Procedure;"

def lookupPrefix : Visibility.Prefix → Lookup
  | .localFunctions => .localTable
  | .packageFunctions => .libraryTable

theorem ordinary_equation (text : Text) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (locals : ProcedureBindings.Metadata) (p : Nat) :
    resolver.ordinary text ctx catalog locals p =
      let ref := QualifiedNames.read text.bytes p
      (Visibility.selectPrefix text ctx catalog {} ref).bind fun pre => (lookupPrefix pre).eval text catalog locals ref := by
  unfold Resolver.ordinary
  dsimp only
  generalize QualifiedNames.read text.bytes p = ref
  cases role : catalog.role <;> by_cases after : ref.after = 0 <;> by_cases bare : ref.qualifierFirst = 0 <;>
    simp [Visibility.selectPrefix, role, after, bare]
  all_goals first
    | cases Visibility.hidden text ctx catalog (Visibility.member ref) {} <;> rfl
    | cases Visibility.hidden text ctx catalog (Visibility.qualifier ref) {} <;>
      cases sameName text (Visibility.qualifier ref) ⟨catalog.library.nameFirst, catalog.library.nameAfter⟩ <;> rfl


def localName (text : Source) (locals : ProcedureBindings.Metadata) (name : NameSpan) (id : Nat) : Bool :=
  let item := ProcedureBindings.signature locals id
  Named.equalName text item.first item.after name.first name.after

theorem local_newest (text : Source) (locals : ProcedureBindings.Metadata) (name : NameSpan)
    (valid : 0 < name.first ∧ name.first < name.after) (limit : Nat) :
    ProcedureBindings.lookupFrom text locals name.first name.after limit = Visibility.newest (localName text locals name) limit := by
  have present : ¬(name.first = 0 ∨ name.after ≤ name.first) := by omega
  induction limit with
  | zero => rfl
  | succ limit ih =>
    rw [ProcedureBindings.lookupFrom, Visibility.newest, ite_eq_right present, ih]
    rfl

def Selected (text : Text) (catalog : Visibility.Catalog) (locals : ProcedureBindings.Metadata)
    (ref : QualifiedNames.Reference) : Visibility.Prefix → Identity → Prop
  | .localFunctions, .localProcedure id =>
    Visibility.Latest (localName text.bytes locals (Visibility.member ref)) locals.items.length id
  | .packageFunctions, .libraryProcedure id =>
    Visibility.Latest (Visibility.packageName text catalog.library (Visibility.member ref)) catalog.library.completed id ∧
      catalog.library.protectedRoutineCount < id ∧ (catalog.library.routineAt id).kind = .procedure
  | _, _ => False

private theorem lookup_iff (text : Text) (catalog : Visibility.Catalog) (locals : ProcedureBindings.Metadata)
    (ref : QualifiedNames.Reference) (span : 0 < ref.first ∧ ref.first < ref.after) (pre : Visibility.Prefix)
    (id : Identity) (after : Nat) :
    (lookupPrefix pre).eval text catalog locals ref = some (id, after) ↔ Selected text catalog locals ref pre id ∧ ref.after = after := by
  cases pre with
  | localFunctions =>
    let index := Visibility.newest (localName text.bytes locals (Visibility.member ref)) locals.items.length
    have found : ProcedureBindings.lookup text.bytes locals ref.first ref.after = index :=
      local_newest text.bytes locals (Visibility.member ref) span _
    by_cases empty : index = 0
    · have missing : ∀ i, ¬ Visibility.Latest (localName text.bytes locals (Visibility.member ref)) locals.items.length i := by
        intro i row
        have chosen := (Visibility.newest_iff row.positive).mpr row
        have positive := row.positive
        change index = i at chosen
        omega
      cases id <;> simp [Lookup.eval, lookupPrefix, found, empty, Selected, missing]
    · have picked := (Visibility.newest_iff (Nat.pos_of_ne_zero empty)).mp rfl
      have latest (i : Nat) : Visibility.Latest (localName text.bytes locals (Visibility.member ref)) locals.items.length i ↔ index = i :=
        ⟨fun h => (Visibility.newest_iff h.positive).mpr h, fun e => e ▸ picked⟩
      cases id <;> simp [Lookup.eval, lookupPrefix, found, empty, Selected, latest]
  | packageFunctions =>
    let index := Visibility.newest (Visibility.packageName text catalog.library (Visibility.member ref)) catalog.library.completed
    have found : lookupRoutine text catalog.library (Visibility.member ref) true = index :=
      Visibility.lookupPackage_newest _ _ _ _
    have latest (i : Nat) : Visibility.Latest (Visibility.packageName text catalog.library (Visibility.member ref)) catalog.library.completed i ↔
        index ≠ 0 ∧ index = i := by
      constructor
      · intro h
        have chosen : index = i := (Visibility.newest_iff h.positive).mpr h
        exact ⟨chosen ▸ Nat.ne_of_gt h.positive, chosen⟩
      · rintro ⟨positive, rfl⟩
        exact (Visibility.newest_iff (Nat.pos_of_ne_zero positive)).mp rfl
    cases id <;> by_cases positive : index = 0 <;> cases kind : (catalog.library.routineAt index).kind <;>
      simp [Lookup.eval, lookupPrefix, found, Selected, latest, positive, kind] <;> grind

/-- The declaration selected at this cursor is the most recent matching local
or completed package routine visible at this particular reference. -/
def OrdinaryHeadAt (text : Text) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (locals : ProcedureBindings.Metadata) (p : Nat) (id : Identity) (after : Nat) : Prop :=
  ∃ ref pre, QualifiedNames.At text.bytes p ref ∧ Visibility.VisiblePrefix text ctx catalog {} ref pre ∧
    Selected text catalog locals ref pre id ∧ ref.after = after

theorem ordinary_iff {text : Text} {ctx catalog locals p id after} (bound : p ≤ text.bytes.length + 1) :
    resolver.ordinary text ctx catalog locals p = some (id, after) ↔ OrdinaryHeadAt text ctx catalog locals p id after := by
  rw [ordinary_equation]
  constructor
  · intro chosen
    obtain ⟨pre, route, found⟩ := Option.bind_eq_some_iff.mp chosen
    have visible := (Visibility.selectPrefix_iff _ _ _ _ _ _).mp route
    have span := QualifiedNames.read_success text.bytes p bound visible.1
    exact ⟨_, pre, QualifiedNames.read_sound _ _ visible.1, visible,
      (lookup_iff _ _ _ _ ⟨span.1, span.2.1⟩ _ _ _).mp found⟩
  · rintro ⟨ref, pre, source, visible, selected, ending⟩
    have read := QualifiedNames.read_complete source
    have span := QualifiedNames.read_success text.bytes p bound (read ▸ visible.1)
    rw [read] at span ⊢
    exact Option.bind_eq_some_iff.mpr ⟨pre, (Visibility.selectPrefix_iff _ _ _ _ _ _).mpr visible,
      (lookup_iff _ _ _ _ ⟨span.1, span.2.1⟩ _ _ _).mpr ⟨selected, ending⟩⟩

/-- A qualified protected procedure takes priority over ordinary lookup. Its
source extent includes the third member in Main's two-qualification form. -/
def HeadAt (text : Text) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (locals : ProcedureBindings.Metadata) (p : Nat) (id : Identity) (after : Nat) : Prop :=
  (∃ i, id = .libraryProcedure i ∧ Resolution.Selected catalog text ctx p .procedure i after) ∨
    (Resolution.read catalog text ctx p .procedure = none ∧ OrdinaryHeadAt text ctx catalog locals p id after)

theorem resolve_iff {text : Text} {ctx catalog locals p id after} (bound : p ≤ text.bytes.length + 1) :
    resolver.eval text ctx catalog locals p = some (id, after) ↔ HeadAt text ctx catalog locals p id after := by
  unfold Resolver.eval HeadAt
  rw [Resolution.Native.reader_meaning]
  cases picked : Resolution.read catalog text ctx p .procedure with
  | none =>
    have missing : ∀ i, ¬Resolution.Selected catalog text ctx p .procedure i after := by
      intro i selected
      rw [← Resolution.read_iff, picked] at selected
      contradiction
    simp only [missing, and_false, exists_false, false_or, true_and]
    rw [← ordinary_iff bound]
    split
    · rename_i rejected
      simp [Resolver.ordinary, rejected]
    · rfl
  | some pair =>
    obtain ⟨i, stop⟩ := pair
    have selected := Resolution.read_iff.mp picked
    obtain ⟨_, _, _, _, roles⟩ := selected.slot
    have head := selected.head.1
    have eligible : ¬((QualifiedNames.read text.bytes p).after = 0 ∨ catalog.role = .noUserCalls ∨ catalog.role = .protectedAction) := by
      rcases roles with role | role <;> simp [head, role]
    rw [ite_eq_right eligible]
    simp only [reduceCtorEq, false_and, or_false]
    constructor
    · intro result
      cases Option.some.inj result
      exact ⟨i, rfl, selected⟩
    · rintro ⟨other, rfl, source⟩
      have same := Option.some.inj (picked.symm.trans (Resolution.read_iff.mpr source))
      cases same
      rfl

theorem HeadAt.not_protectedAction {text : Text} {ctx catalog locals p id after}
    (source : HeadAt text ctx catalog locals p id after) (bound : p ≤ text.bytes.length + 1) :
    catalog.role ≠ .protectedAction := by
  intro role
  have resolved := (resolve_iff bound).mpr source
  simp [Resolver.eval, role] at resolved

def resolverHeader := expectedTokens "(Text : String; Context : Body_Context; Catalog : Function_Catalog; Locals : Procedures.Metadata; Position : Literal_Position) return Procedure_Head"

structure HeadChecked (tokens : List String) : Prop where
  declaration : functionHeader "resolve_procedure" ";" tokens = some (resolverHeader ++ expectedTokens
    "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog) and then Procedures.Valid_Metadata (Text, Locals), Post => (if Resolve_Procedure'Result.Origin = No_Procedure then Resolve_Procedure'Result.After = 0 else Resolve_Procedure'Result.After in Position + 1 .. Text'Last + 1 and then Valid_Procedure_Head (Catalog, Locals, Resolve_Procedure'Result))")
  header : functionHeader "resolve_procedure" "is" tokens = some resolverHeader
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "resolve_procedure" tokens = some resolver.render

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
