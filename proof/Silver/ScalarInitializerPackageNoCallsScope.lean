module

public import Silver.ApplicationPackageGlobalSeedRows
public import Silver.ScalarInitializerPackageNoCallsBoolean

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls
open Compose Compose.Expressions Predicate ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageObjectRows ApplicationPackageInitializers

/-- Package specifications and their private states install unqualified
Boolean bindings. Qualification belongs to the later Main import frame. -/
def BareFlags (names : BooleanBindings.Environment) : Prop := ∀ item ∈ names, item.qualifierFirst = 0

theorem object_bare {reader : BooleanElaboration.Native.Reader} {text : Source} {frame : ParserState}
    {info : PackageBindings.Metadata} {out : ObjectResult} (prior : BareFlags frame.booleanNames)
    (parsed : objectStep (modelObjectCalls reader) text frame info false = out)
    (present : out.frame.position ≠ 0) : BareFlags out.frame.booleanNames := by
  obtain ⟨storage, _, kept⟩ := objectStep_storage parsed present
  intro item member
  cases kind : out.mark.kind with
  | integer =>
      obtain ⟨_, _, same⟩ := storage.integerStorage kind
      exact prior item (kept.subset (same ▸ member))
  | boolean =>
      obtain ⟨_, stored, _⟩ := storage.booleanStorage kind
      rw [stored] at member
      rcases List.mem_append.mp member with old | added
      · exact prior item (kept.subset old)
      · cases List.mem_singleton.mp added
        rfl

private theorem subtype_flags {text : Source} {before after : ParserState}
    (read : SubtypeDeclarationAt text false before after) : after.booleanNames = before.booleanNames := by
  cases read
  rfl

theorem specification_step_bare {reader : BooleanElaboration.Native.Reader} {text : Source}
    {before after : SpecificationState} {inventory : SpecificationSyntax}
    (source : inventory.SourceAt reader text before after) (prior : BareFlags before.exports.booleanNames) :
    BareFlags after.exports.booleanNames := by
  cases inventory with
  | routine =>
      change specificationRoutine (modelSpecificationCalls reader) text before = .next after at source
      dsimp only [specificationRoutine] at source
      split at source
      · contradiction
      · obtain ⟨rfl, _⟩ := continue_specification_next source
        exact prior
  | subtype inventory =>
      have run := source.1
      dsimp only [specificationSubtype, modelSpecificationCalls] at run
      split at run
      · contradiction
      · rename_i present
        have flags := subtype_flags (subtype_declaration_sound text before.exports false present)
        split at run
        · contradiction
        · unfold appendExport at run
          obtain ⟨rfl, _⟩ := continue_specification_next run
          exact flags.symm ▸ prior
  | object out inventory =>
      have run := source.1
      have parsed := source.2.1
      have accepted := specification_object_present parsed run
      dsimp only [specificationObject, modelSpecificationCalls] at run
      simp only [parsed, accepted.1, accepted.2, decide_false, Bool.not_true, Bool.or_self,
        Bool.false_eq_true, ite_false] at run
      unfold appendExport at run
      obtain ⟨rfl, _⟩ := continue_specification_next run
      exact object_bare prior parsed accepted.1

theorem specification_start_bare (calls : SpecificationCalls) (text : Source) (info : PackageBindings.Metadata)
    {state : SpecificationState} (entered : specificationStart calls text info = .loop state) :
    BareFlags state.exports.booleanNames := by
  dsimp only [specificationStart] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · cases entered
      exact fun _ h => (List.not_mem_nil h).elim

def exitBare : SpecificationExit → Prop
  | .returned _ => True
  | .ready state => BareFlags state.exports.booleanNames

/-- The mask argument is used at each pre-declaration frame, including the
first declaration. The final exports are also the package body's global seed. -/
theorem specification_bare {reader : BooleanElaboration.Native.Reader} {text : Source}
    {before : SpecificationState} {rows : List SpecificationItem} {exit : SpecificationExit}
    (history : SpecificationInventories reader text before rows exit) (prior : BareFlags before.exports.booleanNames) :
    (∀ row ∈ rows, BareFlags row.before.exports.booleanNames) ∧ exitBare exit := by
  induction history with
  | returned => exact ⟨by simp, trivial⟩
  | ready step =>
      cases specification_ready_same step
      exact ⟨by simp, prior⟩
  | @next row rest exit step source history ih =>
      obtain ⟨later, final⟩ := ih (specification_step_bare source prior)
      exact ⟨fun current member => (List.mem_cons.mp member).elim (fun h => h ▸ prior) (later current), final⟩

theorem globals_bare {reader : BooleanElaboration.Native.Reader} {calls : UnitCalls} {text : Source}
    {before after : UnitState} {rows : List StateObject} (history : StateObjects calls text before rows after)
    (original : ∀ row ∈ rows, calls.objectAt text row.before.globals row.before.info false =
      objectStep (modelObjectCalls reader) text row.before.globals row.before.info false)
    (prior : BareFlags before.globals.booleanNames) :
    (∀ row ∈ rows, BareFlags row.before.globals.booleanNames) ∧ BareFlags after.globals.booleanNames := by
  induction history with
  | finished => exact ⟨by simp, prior⟩
  | @added row following final phase selected capacity parsed advanced writable rest ih =>
      have next := object_bare prior ((original row List.mem_cons_self).symm.trans parsed) (by omega)
      obtain ⟨later, done⟩ := ih (fun r mem => original r (List.mem_cons_of_mem _ mem)) next
      exact ⟨fun r mem => (List.mem_cons.mp mem).elim (fun h => h ▸ prior) (later r), done⟩

end Silver.ScalarFunctions.Initializers.PackageNoCalls
