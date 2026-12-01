module

public import Silver.ScalarInitializerCatalogOperands
public import Silver.ScalarInitializerMainPhysicalScan

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ClosedPhysical
open Occurrence Occurrence.Mixed Predicate Compose ExpressionFunctions

abbrev Storage := ArrayBindings.InitializerCells.Storage

/-- The two calls made by Function_Local_At share the original physical frame
and catalogue. Only the first nonzero result is used. -/
noncomputable def declaration (file : OriginalFile) (state : ParserState) (cells : Storage)
    (arguments : Bool) (catalog : Visibility.Catalog) : ParserState :=
  let scalar := NativeInteger.declaration (CatalogOperands.integer file) file.prefixBytes state cells arguments catalog
  let flag := NativeBoolean.run (fun bytes c p facts _ values visible => CatalogOperands.condition file bytes c p facts values visible)
    file.prefixBytes state cells arguments catalog
  if scalar.position ≠ 0 then scalar else flag

/-- Both local loops stop at the first begin. The common scanner also exposes
the individual successful calls through MainDispatch.scan_source. -/
noncomputable abbrev scan (file : OriginalFile) (arguments : Bool) (catalog : Visibility.Catalog) (cells : Storage) :=
  MainDispatch.scan file.prefixBytes (fun state => declaration file state cells arguments catalog)

theorem functionHeader_matches {text outer arguments} {p : Prefix} (prior : p.Matches outer)
    (header : FunctionHeaderReady text outer arguments) : p.Matches (functionHeaderFrame text outer arguments) := by
  constructor
  · rw [header.items]; exact prior.firsts
  · exact prior.signatures.trans header.catalogPrefix.symm

theorem procedureHeader_matches {text outer arguments} {p : Prefix} (prior : p.Matches outer)
    (header : ProcedureHeaderReady text outer arguments) : p.Matches (procedureHeaderFrame text outer arguments) := by
  constructor
  · rw [header.functions]; exact prior.firsts
  · rw [header.functions, header.arrayTypes]; exact prior.signatures

theorem closedMatched (header : ParserState) (proc : Bool) (prior : Prefix) (matched : prior.Matches header) :
    CatalogOperands.Matched closedContext (closedObjectScope header proc prior) header := by
  let catalog := (closedObjectScope header proc prior).catalog
  have locals : catalog.locals = header.functions := by cases proc <;> rfl
  have library : catalog.library = {} := by cases proc <;> rfl
  let p := Ordinary.closedPrefix prior
  change SameDeclarations (CatalogDeclarations.lookup catalog header.arrayNames.types) prior.closed
  rw [← Ordinary.closedPrefix_bodies prior emptyFrame]
  apply CatalogDeclarations.sameDeclarations catalog header.arrayNames.types p
  · rw [locals]; exact matched.firsts
  · rw [locals]; exact matched.signatures
  · intro i slot selected
    change ([] : List (Option PackageFunction))[i]? = some slot at selected
    simp at selected
  · rw [library]; rfl
  · rw [library]; exact Nat.zero_le _

private theorem scalarResult {file ctx state before} {s : Scope} (stored : StoredPrefix file ctx state before)
    (layout : s.layout = localLayout) (matched : CatalogOperands.Matched ctx s state)
    (bound : state.position ≤ file.prefixBytes.length + 1) (args : Bool) :
    let g := storedReaders file ctx s state before
    NativeInteger.declaration (CatalogOperands.integer file) file.prefixBytes state before.cells args s.catalog =
      MainDispatch.project (fun row : IntegerDeclarationRead => row.nextState (s.caller ctx before) state)
        (readIntegerDeclaration file args state before ctx s g.integers) := by
  exact (NativeInteger.Frame.run_congr (CatalogOperands.scalarObserved stored layout matched bound)).trans
    (NativeInteger.projected file args state before ctx s _)

private theorem flagResult {file : OriginalFile} {ctx state before} {s : Scope} (valid : file.Valid)
    (stored : StoredPrefix file ctx state before) (layout : s.layout = localLayout) (matched : CatalogOperands.Matched ctx s state)
    (start : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1) (args : Bool) :
    let g := storedReaders file ctx s state before
    NativeBoolean.run (fun bytes c p f _ v cat => CatalogOperands.condition file bytes c p f v cat)
      file.prefixBytes state before.cells args s.catalog =
      MainDispatch.project (fun row : BooleanDeclarationRead => row.nextState file state)
        (readBooleanDeclaration file args state before ctx s g.booleans) := by
  rw [NativeBoolean.run_eq]
  exact (NativeBoolean.finish_congr (CatalogOperands.booleanObserved valid stored layout matched start bound)).trans
    (NativeBoolean.projected file args state before ctx s _)

attribute [local irreducible] readIntegerDeclaration readBooleanDeclaration storedReaders

private theorem selected (file : OriginalFile) (state : ParserState) (before : Facts) (ctx : EntryContext)
    (s : Scope) (g : StoredReaders file) (args : Bool) :
    MainDispatch.project (fun row => row.val.control file state (s.caller ctx before))
      (readStoredObject .closedLocal file args state before ctx s g) =
      match readIntegerDeclaration file args state before ctx s g.integers with
      | some row => row.nextState (s.caller ctx before) state
      | none => MainDispatch.project (fun row : BooleanDeclarationRead => row.nextState file state)
          (readBooleanDeclaration file args state before ctx s g.booleans) := by
  unfold readStoredObject
  dsimp only
  split <;> rename_i read <;> (conv => rhs; rw [read])
  · rfl
  · split <;> rename_i flag <;> (conv => rhs; rw [flag]) <;> rfl

theorem declaration_project {file : OriginalFile} {ctx state before} {s : Scope} (valid : file.Valid)
    (stored : StoredPrefix file ctx state before) (layout : s.layout = localLayout) (matched : CatalogOperands.Matched ctx s state)
    (start : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1) (args : Bool) :
    declaration file state before.cells args s.catalog =
      MainDispatch.project (fun row => row.val.control file state (s.caller ctx before))
        (readStoredObject .closedLocal file args state before ctx s (storedReaders file ctx s state before)) := by
  rw [declaration, scalarResult stored layout matched bound args, flagResult valid stored layout matched start bound args, selected]
  cases read : readIntegerDeclaration file args state before ctx s (storedReaders file ctx s state before).integers with
  | none => rfl
  | some row =>
    exact ite_eq_left (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (readIntegerDeclaration_iff.mp read).advances))

private theorem closedFields {file args state before ctx s g selected}
    (read : readStoredObject .closedLocal file args state before ctx s g = some selected) :
    (selected.val.control file state (s.caller ctx before)).arrayNames.types = state.arrayNames.types ∧
      (selected.val.after file state s ctx before).cells = before.cells := by
  rcases closedReadKind read with ⟨v, kind⟩ | ⟨v, kind⟩ <;> rw [kind] <;> exact ⟨rfl, rfl⟩

/-- Starting at the native cursor, each successful scalar/Boolean call yields
its original initializer, stored interval, bindings and advancing semicolon.
The catalogue stays at the header and the physical array cells stay unchanged. -/
theorem recover {file : OriginalFile} (valid : file.Valid) (s : Scope) (layout : s.layout = localLayout)
    (earlier : EarlierBodiesReady closedContext.schema s.earlier) (args : Bool) (fuel : Nat)
    {state : ParserState} {before : Facts} {stores : Stores} (first : file.first ≤ state.position)
    (bound : state.position ≤ file.prefixBytes.length + 1) (stored : StoredPrefix file closedContext state before)
    (matched : CatalogOperands.Matched closedContext s state) (fits : before.Fits closedInputs stores)
    (success : (scan file args s.catalog before.cells fuel state).position ≠ 0) :
    ∃ result, readStoredObjects .closedLocal file args closedContext s (storedReaders file closedContext s) state before = some result ∧
      result.control = scan file args s.catalog before.cells fuel state := by
  induction fuel generalizing state before stores with
  | zero => exact False.elim (success rfl)
  | succ n ih =>
    rw [scan, MainDispatch.scan] at success ⊢
    split at success
    · exact False.elim (success rfl)
    · rename_i pos
      rw [ite_eq_right pos]
      split at success
      · rename_i stop
        exact ⟨_, (StoredObjectsAt.done pos stop).complete, (ite_eq_left stop).symm⟩
      · rename_i more
        rw [ite_eq_right more]
        split at success
        · exact False.elim (success rfl)
        · rename_i positive
          rw [ite_eq_right positive]
          have eq := declaration_project valid stored layout matched first bound args
          cases chosen : readStoredObject .closedLocal file args state before closedContext s (storedReaders file closedContext s state before) with
          | none => rw [chosen] at eq; exact False.elim (positive (congrArg ParserState.position eq))
          | some row =>
            rw [chosen] at eq
            let next := row.val.control file state (s.caller closedContext before)
            let facts := row.val.after file state s closedContext before
            change declaration file state before.cells args s.catalog = next at eq
            have fields := closedFields chosen
            have types : next.arrayNames.types = state.arrayNames.types := fields.1
            have agree : CatalogOperands.Matched closedContext s next := by
              unfold CatalogOperands.Matched; rw [types]; exact matched
            have checked := row.val.step row.property first bound stored layout
              (storedObject_original valid layout stored row.property) earlier
            obtain ⟨v, _, value, safe, _, _⟩ := Declaration.execute closedInputs_fit fits checked.form checked.admitted
            have nextStored := checked.nextPrefix fits value
            have advanced : remainingAt file.prefixBytes next.position < remainingAt file.prefixBytes state.position := by
              have step : state.position < next.position := checked.span.2.1
              have last : next.position ≤ file.prefixBytes.length + 1 := checked.span.2.2
              unfold remainingAt
              omega
            rw [eq, ← fields.2] at success ⊢
            obtain ⟨tail, rest, endAt⟩ := ih (Nat.le_trans first (Nat.le_of_lt checked.span.2.1)) checked.span.2.2 nextStored agree safe success
            exact ⟨_, (StoredObjectsAt.step pos (by omega) chosen advanced (readStoredObjects_source rest)).complete, endAt⟩

/-- The original Function_Locals result supplies the stored row sequence and
every initializer check before the function or procedure binds its parameters. -/
theorem fromHeader {file : OriginalFile} {outer arguments proc header} (source : ClosedHeaderAt file.prefixBytes outer arguments proc header)
    (valid : file.Valid) (outerValid : Expressions.ValidState file.prefixBytes outer) (first : file.first ≤ header.position)
    (prior : Prefix) {schema : Packages.StateSchema} (safe : prior.Valid schema) (matched : prior.Matches header) (fuel : Nat)
    (accepted : (scan file arguments (closedObjectScope header proc prior).catalog emptyFacts.cells fuel header).position ≠ 0) :
    let s := closedObjectScope header proc prior
    ∃ result, readStoredObjects .closedLocal file arguments closedContext s (storedReaders file closedContext s) header emptyFacts = some result ∧
      result.control = scan file arguments s.catalog emptyFacts.cells fuel header ∧
      ObjectElaboration file closedContext emptyFacts closedInputs (freshStores emptyFrame) result
        (readStoredChecks .closedLocal file arguments closedContext s (storedReaders file closedContext s) header emptyFacts) := by
  let s := closedObjectScope header proc prior
  have earlier : EarlierBodiesReady closedContext.schema s.earlier := by
    refine ⟨fun _ _ _ => rfl, ?_⟩
    intro frame fit id body selected allowed
    exact prior.closed_sound safe selected allowed
  obtain ⟨bound, initial⟩ := source.entry outerValid
  obtain ⟨result, read, out⟩ := recover valid s rfl earlier arguments fuel first bound initial
    (closedMatched header proc prior matched) (emptyFacts_fits closedInputs) accepted
  exact ⟨result, read, out, source.originalElaboration valid outerValid first prior safe read⟩

end Silver.ScalarFunctions.Initializers.ClosedPhysical
