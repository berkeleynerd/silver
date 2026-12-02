module

public import Silver.ScalarInitializerHeaderBoundTrace
public import Silver.ScalarInitializerMainDeclarationPath

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainWalk
open Compose Predicate Occurrence

/-- Locate every object row on the retained native walk, across any
intervening type, function or procedure declarations. -/
theorem Walk.headerInventory {p observed initial final rows checks} (path : Walk p observed initial final rows checks)
    (valid : p.file.Valid) (first : p.file.first ≤ initial.parser.position)
    (bounded : initial.parser.position ≤ p.file.prefixBytes.length + 1) (seed : Ready p initial)
    {args start} (entry : args.Fits p.context) (fit : initial.facts.Fits args start) :
    ∃ sites, sites.map HeaderSite.row = rows ∧ HeaderInventory p.file p.context initial.facts sites final.facts := by
  induction path generalizing start with
  | done => exact ⟨[], rfl, .done _⟩
  | @next s middle final row rest headChecks tailChecks _ _ _ head _ ih =>
    have checked := head.checked valid first bounded seed entry fit
    obtain ⟨stores, _, fitNext⟩ := checked.execution
    obtain ⟨tail, rowsEq, inventory⟩ := ih (Nat.le_trans first (Nat.le_of_lt checked.advances))
      checked.bounded checked.ready fitNext
    cases head with
    | object object chosen =>
      obtain ⟨position, form, a, admitted, factsEq⟩ := checked.rowSource
      let site : HeaderSite := ⟨s.parser, (p.afterObject s object).parser.position, object.val.row p.file s.parser (p.scope s)⟩
      have source := object.val.headerSites object.property bounded seed.objects checked.ready.objects
      have payloads := object.val.headerPayloads object.property bounded seed.objects
      exact ⟨site :: tail, by simp only [List.map_cons, rowsEq]; rfl,
        .step position seed.objects.texts source payloads form admitted (factsEq ▸ inventory)⟩
    | typeDecl | ordinary | procedure | expression => exact ⟨tail, rowsEq, inventory⟩

end Silver.ScalarFunctions.Initializers.MainWalk

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Occurrence MainWalk

private theorem beforeArgument {file : OriginalFile} {header : MainWalk.Cursor} {fallback cursor}
    (read : readArgument file.prefixBytes header.parser = some (fallback, cursor)) (empty : header.facts.texts = fun _ => none) :
    StoredTextPrefix header.parser header.facts := by
  have written := readArgument_iff.mp read
  have noNames : header.parser.names = [] := by cases written <;> assumption
  refine ⟨?_, by simp [noNames], ?_⟩
  · rw [empty, noNames]
    funext i
    simp [TextNames.ofBindings, Bindings.BindingEnvironment.get]
  · intro i info found
    simp [noNames, Bindings.BindingEnvironment.get] at found

/-- The repair of original header bounds chooses all source cursors and
comparisons once, including the optional process-argument declaration. -/
theorem SelectedDeclarations.headerInventory {file schema globals bits library header arguments option final rows checks}
    (selected : SelectedDeclarations file schema globals bits library header arguments option final rows checks)
    (original : file.Valid) (valid : schema.Valid) {initial : Stores}
    (inhabited : header.facts.Fits (sourceMainInputs schema option []) initial)
    (empty : header.facts.texts = fun _ => none) :
    ∃ sites, sites.map HeaderSite.row = rows ∧ HeaderInventory file (mainContext schema globals bits option.isSome) header.facts sites final.facts := by
  cases selected.path with
  | direct scan =>
    exact scan.path.headerInventory original scan.first scan.bounded scan.ready
      (sourceMainInputs_fit valid globals bits none []) inhabited
  | @argument fallback cursor last rest tailChecks read scan =>
    let p := originalMain file schema globals bits (some fallback) library
    let site : HeaderSite := ⟨header.parser, cursor.position, argumentRow file header.parser cursor⟩
    have prefixRows := beforeArgument read empty
    have argument := argument_source_row (file := file) (ctx := p.context) rfl prefixRows.names read
    have entry := sourceMainInputs_fit valid globals bits (some fallback) []
    obtain ⟨_, _, _, fitting, _, _⟩ := Declaration.execute entry inhabited argument.form argument.admitted
    obtain ⟨tail, eq, inventory⟩ := scan.path.headerInventory original scan.first scan.bounded scan.ready entry fitting
    exact ⟨site :: tail, by simp only [List.map_cons, site, eq],
      .step rfl prefixRows (fun _ h => h) (fun _ absent => by cases absent)
        argument.form argument.admitted inventory⟩

/-- Every invocation replays the same located rows in source order. The
initial backing store supplies both actual endpoints in every unused slot.
The last store also satisfies the named-object and dynamic-origin contract. -/
def HeaderBoundsAt (file : OriginalFile) (schema : Packages.StateSchema) (globals : Integer.Analysis)
    (bits : Boolean.Analysis) (header : MainWalk.Cursor) (option : Option Source) (final : MainWalk.Cursor)
    (rows : List Declaration) : Prop :=
    ∃ sites, sites.map HeaderSite.row = rows ∧
      HeaderInventory file (mainContext schema globals bits option.isSome) header.facts sites final.facts ∧
      ∀ (raw : Arguments.Runtime.Arguments) {before : Stores}
        (_ : header.facts.Fits (sourceMainInputs schema option raw) before) (backing : BoundsStore),
        let args := sourceMainInputs schema option raw
        let start : Stores := {before with texts := fun i => ⟨(before.texts i).bytes, backing i⟩}
        NamesBoundsValid final.parser.names ∧ final.parser.names.length ≤ maxBindings ∧
          ∃ after, HeaderBoundsTrace (mainContext schema globals bits option.isSome) args header.facts start sites after ∧
            executeDeclarations args start rows = some after ∧
            final.facts.Fits args after ∧ Trace (mainContext schema globals bits option.isSome) args header.facts start rows final.facts after ∧
            Bindings.Fits final.parser.names.shape args.input (fun i => (after.texts i).bytes) ∧
            (TextStore.bounds after.texts).Compatible final.parser.names args.input

theorem SelectedDeclarations.headerSiteBounds {file schema globals bits library header arguments option final rows checks}
    (selected : SelectedDeclarations file schema globals bits library header arguments option final rows checks)
    (original : file.Valid) (valid : schema.Valid) {initial : Stores}
    (inhabited : header.facts.Fits (sourceMainInputs schema option []) initial)
    (empty : header.facts.texts = fun _ => none) :
    HeaderBoundsAt file schema globals bits header option final rows := by
  obtain ⟨sites, eq, inventory⟩ := selected.headerInventory original valid inhabited empty
  refine ⟨sites, eq, inventory, ?_⟩
  intro raw before fit backing
  let args := sourceMainInputs schema option raw
  let start : Stores := {before with texts := fun i => ⟨(before.texts i).bytes, backing i⟩}
  have startFit : header.facts.Fits args start :=
    {fit with texts := by rw [empty]; intro _ _ unused; cases unused}
  have origins : header.facts.texts.DynamicBounds args.input start.texts := by
    rw [empty]; intro _ _ unused; cases unused
  obtain ⟨after, trace, _⟩ := inventory.execute (sourceMainInputs_fit valid globals bits option raw) startFit origins
  obtain ⟨metadata, count, out, ran, fitOut, actual, bytes, compatible⟩ := selected.headerBounds valid raw fit empty backing
  have executed := trace.executed
  rw [eq] at executed
  cases Option.some.inj (executed.symm.trans ran)
  exact ⟨metadata, count, after, trace, ran, fitOut, actual, bytes, compatible⟩

end Silver.ScalarFunctions.Initializers.MainPhysical
