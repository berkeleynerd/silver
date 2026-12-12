module

public import Silver.ScalarProcedureCallNativeHead

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open PackageBindings Predicate SourceBridge

def validHead (catalog : Visibility.Catalog) (locals : ProcedureBindings.Metadata) : Head → Bool
  | some (.localProcedure id, _) => decide ((catalog.role = .main ∨ catalog.role = .closedLocal) ∧ id ≤ locals.items.length)
  | some (.libraryProcedure id, _) => decide ((catalog.role = .main ∨ catalog.role = .packageRoutine) ∧
      id ≤ catalog.library.completed ∧ (catalog.library.routineAt id).kind = .procedure)
  | none => false

theorem resolve_post {text : Text} {ctx catalog locals p id after} (bound : p ≤ text.bytes.length + 1)
    (found : resolver.eval text ctx catalog locals p = some (id, after)) :
    p < after ∧ after ≤ text.bytes.length + 1 ∧ validHead catalog locals (some (id, after)) = true := by
  rcases (resolve_iff bound).mp found with ⟨i, rfl, protectedRow⟩ | ⟨_, ordinary⟩
  · obtain ⟨_, active, _, kind, roles, advances, extent⟩ := protectedRow.bounds bound
    exact ⟨advances, extent, decide_eq_true ⟨roles, active, kind⟩⟩
  · obtain ⟨ref, pre, physical, visible, selected, rfl⟩ := ordinary
    have eq := QualifiedNames.read_complete physical
    have span := QualifiedNames.read_success text.bytes p bound (eq ▸ visible.1)
    rw [eq] at span
    refine ⟨span.2.2.1, span.2.2.2, ?_⟩
    cases pre <;> cases id <;> simp only [Selected] at selected
    · rcases visible with ⟨_, route⟩
      cases role : catalog.role <;> simp_all [validHead, selected.active]
    · rcases visible with ⟨_, route⟩
      cases role : catalog.role <;> simp_all [validHead, selected.1.active]

def signature (catalog : Visibility.Catalog) (locals : ProcedureBindings.Metadata) : Head → ProcedureBindings.Signature
  | none => ProcedureBindings.emptySignature
  | some (.localProcedure id, _) => ProcedureBindings.signature locals id
  | some (.libraryProcedure id, _) =>
    let item := catalog.library.routineAt id
    ⟨item.specName.first, item.specName.after, item.formalFirst, item.count, item.effectSummary⟩

def formalLimit (catalog : Visibility.Catalog) (locals : ProcedureBindings.Metadata) : Head → Nat
  | some (.localProcedure _, _) => locals.parameters.length
  | _ => catalog.library.parameters.length

def formal (catalog : Visibility.Catalog) (locals : ProcedureBindings.Metadata) (head : Head)
    (slot : Nat) : ProcedureBindings.Formal :=
  match head with
  | some (.localProcedure _, _) => ProcedureBindings.parameter locals slot
  | _ => ApplicationPackageCalls.outputFormal (catalog.library.parameterAt slot)

def association (text : Text) (catalog : Visibility.Catalog) (locals : ProcedureBindings.Metadata)
    (id : Identity) (cursor first last ordinal : Nat) (named : Bool) : ActualAssociation :=
  match id with
  | .localProcedure _ => procedureAssociation text.bytes cursor locals first last ordinal named
  | .libraryProcedure i => inputAssociation text catalog (.packageFunction i) cursor first last ordinal named

theorem association_slot {text catalog locals id cursor first last ordinal named}
    (inside : first ≤ ordinal ∧ ordinal ≤ last)
    (present : (association text catalog locals id cursor first last ordinal named).formal ≠ 0) :
    first ≤ (association text catalog locals id cursor first last ordinal named).formal ∧
      (association text catalog locals id cursor first last ordinal named).formal ≤ last := by
  cases id with
  | localProcedure => exact procedureAssociation_formal inside present
  | libraryProcedure => exact inputAssociation_slot inside present

def slots (item : ProcedureBindings.Signature) := List.range' item.formalFirst item.count

def semanticSignature (catalog : Visibility.Catalog) (locals : ProcedureBindings.Metadata)
    (head : Head) (types : ArrayBindings.TypeEnvironment) : ScalarProcedures.Signature :=
  ⟨(slots (signature catalog locals head)).map fun i => ProcedureBindings.formalModel (formal catalog locals head i) types⟩

private theorem local_formals (locals : ProcedureBindings.Metadata) (types : ArrayBindings.TypeEnvironment)
    (first count : Nat) : (List.range' first count).map (fun i => ProcedureBindings.formalModel (ProcedureBindings.parameter locals i) types) =
      ProcedureBindings.formalModels locals first count types := by
  induction count generalizing first with
  | zero => rfl
  | succ n ih => simp only [List.range'_succ, List.map_cons, ProcedureBindings.formalModels, ih]

theorem local_signature (catalog : Visibility.Catalog) (locals : ProcedureBindings.Metadata) (id after types) :
    semanticSignature catalog locals (some (.localProcedure id, after)) types =
      ProcedureBindings.signatureModel locals (ProcedureBindings.signature locals id) types := by
  exact congrArg ScalarProcedures.Signature.mk (local_formals locals types _ _)

theorem library_formal (f : PackageBindings.Formal) (types : ArrayBindings.TypeEnvironment) :
    ProcedureBindings.formalModel (ApplicationPackageCalls.outputFormal f) types = f.semantic := by
  cases f with
  | mk _ _ _ _ kind _ _ mode => cases kind <;> cases mode <;> rfl

theorem library_signature (catalog : Visibility.Catalog) (locals : ProcedureBindings.Metadata) (id after types)
    (kind : (catalog.library.routineAt id).kind = .procedure) :
    (catalog.library.routineAt id).signature catalog.library =
      .procedure (semanticSignature catalog locals (some (.libraryProcedure id, after)) types) := by
  simp only [Routine.signature, kind, semanticSignature, slots, signature, formal, library_formal, Routine.formals,
    List.range'_eq_map_range, List.map_map]
  rfl

def catalogArguments := expectedTokens "(Catalog : Function_Catalog; Locals : Procedures.Metadata; Head : Procedure_Head)"
def validPre := expectedTokens "with Global => null, Pre => Valid_Procedure_Head (Catalog, Locals, Head)"

structure FormalsChecked (tokens : List String) : Prop where
  validHeader : functionHeader "valid_procedure_head" "is" tokens = some (catalogArguments ++ expectedTokens "return Boolean")
  validBody : expressionDeclaration "valid_procedure_head" tokens = some (expectedTokens
    "case Head.Origin is when Local_Procedure => Catalog.Role in Main_Unit | Closed_Local and then Head.Local_Id <= Locals.Count, when Library_Procedure => Catalog.Role in Main_Unit | Package_Routine and then Head.Library_Id <= Catalog.Library_Info.Completed and then Catalog.Library_Info.Routines (Head.Library_Id).Kind = Packages.Procedure_Routine, when No_Procedure => False", [])
  sigHeader : functionHeader "procedure_signature" "is" tokens = some (catalogArguments ++ expectedTokens "return Procedures.Signature")
  sigBody : expressionDeclaration "procedure_signature" tokens = some (expectedTokens
    "case Head.Origin is when No_Procedure => Procedures.Empty_Signature, when Local_Procedure => Locals.Items (Head.Local_Id), when Library_Procedure => (declare Item : constant Packages.Routine := Catalog.Library_Info.Routines (Head.Library_Id); begin (Item.Spec_Name.First, Item.Spec_Name.After, Item.Formal_First, Item.Count, Item.Effects))", validPre)
  limitHeader : functionHeader "procedure_formal_limit" "is" tokens = some (catalogArguments ++ expectedTokens "return Procedures.Formal_Count")
  limitBody : expressionDeclaration "procedure_formal_limit" tokens = some (expectedTokens
    "if Head.Origin = Local_Procedure then Locals.Parameter_Count else Catalog.Library_Info.Parameter_Count", validPre)
  formalHeader : functionHeader "procedure_formal" "is" tokens = some (expectedTokens
    "(Catalog : Function_Catalog; Locals : Procedures.Metadata; Head : Procedure_Head; Slot : Procedures.Formal_Index) return Procedures.Formal")
  formalBody : expressionDeclaration "procedure_formal" tokens = some (expectedTokens
    "if Head.Origin = Local_Procedure then Locals.Parameters (Slot) else (declare Item : constant Packages.Formal := Catalog.Library_Info.Parameters (Slot); begin (Item.Spec_Name.First, Item.Spec_Name.After, Item.Kind, Item.Bounds, 0, Item.Mode))",
    validPre ++ expectedTokens "and then Slot <= Procedure_Formal_Limit (Catalog, Locals, Head)")
  inputHeader : functionHeader "input_formal" "is" tokens = some (expectedTokens "(Item : Procedures.Formal) return Functions.Formal")
  inputBody : expressionDeclaration "input_formal" tokens = some (expectedTokens "(Item.First, Item.After, Item.Kind, Item.Bounds, Item.Type_Id)", [])

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
