module

public import Silver.ApplicationPackageUnitObjectTypes
public import Silver.ApplicationPackageUnitImports

@[expose] public section

namespace Silver.ApplicationPackageBodies
open Compose Compose.Expressions ApplicationPackageDeclarations ApplicationPackageNames PackageBindings

set_option backward.dsimp.instances true

attribute [local irreducible] Names.readContext objectStep readCompletion tokenAfter packageWord sparkPragmaAfter PackageBindings.sameName

structure UnitDomain (text : Source) (state : UnitState) : Prop where
  frame : ReaderFrame text state.globals
  metadata : state.info.Typed

private theorem body_name_typed {info : Metadata} (typed : info.Typed)
    (loaded : Bool) (first last : Nat) (name : (NameSpan.mk first last).Typed) :
    ({info with ioLoaded := loaded, bodyNameFirst := first, bodyNameAfter := last} : Metadata).Typed :=
  ⟨typed.1, name, typed.2.2⟩

theorem append_state_typed {info : Metadata} (typed : info.Typed)
    (item : StateDeclaration) (itemTyped : item.Typed) (space : info.states.length ≠ maxStates) :
    ({info with states := info.states ++ [item]} : Metadata).Typed := by
  rcases typed with ⟨name, bodyName, units, exports, states, routines, completed, parameters,
    exportTypes, stateTypes, routineTypes, parameterTypes⟩
  refine ⟨name, bodyName, units, exports, ?_, routines, completed, parameters, exportTypes, ?_, routineTypes, parameterTypes⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · intro value member
    rcases List.mem_append.mp member with prior | added
    · exact stateTypes value prior
    · obtain rfl := List.mem_singleton.mp added
      exact itemTyped

/-- Both package-name cursors are produced by the original lexical readers. -/
theorem unitReaders_entry_domain (reader : BooleanElaboration.Native.Reader)
    (completion : Source → ParserState → Metadata → CompletionResult)
    {text : Source} (valid : ValidText text) (exports : ParserState) (framed : ReaderFrame text exports)
    (info : Metadata) (typed : info.Typed) {state : UnitState}
    (entered : startUnit (unitReaders reader completion) text exports info = .continued state) :
    UnitDomain text state := by
  have frame := ObjectLibraries.unit_start_framed reader
    (unitReaders reader completion) framed info entered
  refine ⟨frame, ?_⟩
  dsimp +instances only [startUnit, unitReaders] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · cases entered
      apply body_name_typed typed
      have word (position : Nat) (word : String) : ValidCursor text (packageWord text position word) := by
        change packageWord text position word ≤ text.length + 1
        unfold ApplicationPackageNames.packageWord
        dsimp +instances only
        split
        · exact model_name_valid text _
        · exact Nat.zero_le _
      let clauses := Names.readContext text (info.units .packageBody).first 0 0
      let bodyEnd := packageWord text (packageWord text clauses.after "package") "body"
      have first := model_skip_valid text bodyEnd (word _ "body")
      have last := model_name_valid text (skipAt text bodyEnd)
      unfold NameSpan.Typed
      change _ ≤ maxSourceLength + 1 ∧ _ ≤ maxSourceLength + 1
      exact ⟨Nat.le_trans first (Nat.add_le_add_right valid.2 1),
        Nat.le_trans last (Nat.add_le_add_right valid.2 1)⟩

theorem unit_start_domain (reader : BooleanElaboration.Native.Reader) (calls : CompletionCalls)
    {text : Source} (valid : ValidText text) (exports : ParserState) (framed : ReaderFrame text exports)
    (info : Metadata) (typed : info.Typed) {state : UnitState}
    (entered : startUnit (bodyReaders reader calls) text exports info = .continued state) :
    UnitDomain text state :=
  unitReaders_entry_domain reader _ valid exports framed info typed entered

end Silver.ApplicationPackageBodies
