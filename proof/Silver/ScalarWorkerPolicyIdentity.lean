module

public import Silver.ScalarWorkerPolicyAliLayout

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Report.Graph
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open StaticTasks.Graph.Native (check canonical)

set_option maxHeartbeats 900000

/-- The ALI row parser resolves the first matching owner before accepting
a progress step. A complete row census thus excludes a name collision. -/
def selectedOwner (n : Names) (main : Bool) (word : Ali.Bytes) :=
  entities.find? fun e => (!main || e == .root) && check word (e.name n main).toList

def Resolved (n : Names) (main : Bool) : Event → Prop
  | .owned e _ _ _ => selectedOwner n main (e.name n main).toList = some e
  | _ => True

private theorem decoded {n main kind args tail event}
    (parsed : decode n main kind args tail = some event) : Resolved n main event := by
  unfold decode at parsed
  split at parsed
  · cases parsed
    trivial
  · split at parsed
    · split at parsed
      · cases parsed
        trivial
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at parsed
        obtain ⟨word, _, e, selected, stage, _, rfl⟩ := parsed
        have test := List.find?_some selected
        have matched := (Bool.and_eq_true_iff.mp test).2
        rw [check, Ali.Native.match_capture, Ali.matchesWord, decide_eq_true_eq] at matched
        change selectedOwner n main (e.name n main).toList = some e
        rw [← matched.2]
        exact selected
    · contradiction

private def Identified (env : Env) (s : State) : Prop :=
  ∀ event ∈ s.2, Resolved env.names env.source.main event

private theorem next {env : Env} {s t : State} {line tail}
    (known : Identified env s) (parsed : row env s line tail = some t) : Identified env t := by
  unfold row at parsed
  split at parsed
  · cases parsed
    exact known
  · split at parsed
    · obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp parsed
      cases same
      exact known
    · contradiction
    · split at parsed
      · split at parsed
        · split at parsed
          · split at parsed
            · cases parsed
              exact known
            · contradiction
          · obtain ⟨event, decodedEvent, same⟩ := Option.bind_eq_some_iff.mp parsed
            cases same
            intro e member
            rcases List.mem_cons.mp member with rfl | old
            · exact decoded decodedEvent
            · exact known e old
        · contradiction
      · contradiction

private theorem history {env : Env} {s t : State} {rows : List Ali.Line}
    (known : Identified env s)
    (parsed : rows.foldlM (canonical (dispatch.run env)) s = some t) : Identified env t := by
  induction rows generalizing s with
  | nil => cases parsed; exact known
  | cons line rows ih =>
    rw [List.foldlM_cons] at parsed
    obtain ⟨u, step, later⟩ := Option.bind_eq_some_iff.mp parsed
    exact ih (next known step) later

variable {env : Env} {rows : List Ali.Line} {h : Ali.Header}

theorem Observed.distinct (ok : Observed env rows h) (unit : env.source.main = false) :
    ∀ e f : Entity, e.name env.names false = f.name env.names false → e = f := by
  obtain ⟨seen, events, parsed, checked⟩ := ok.parsed
  have known := history (env := env) (by intro e member; contradiction) parsed
  rw [unit] at checked
  have resolved (e : Entity) : selectedOwner env.names false (e.name env.names false).toList = some e := by
    obtain ⟨xs, tail, event, _⟩ := checked.required e .direct (by cases e <;> decide)
    have value := known _ (List.mem_reverse.mp event)
    rw [unit] at value
    exact value
  intro e f same
  exact Option.some.inj ((resolved e).symm.trans (by rw [same, resolved]))

theorem Observed.direct (ok : Observed env rows h) (unit : env.source.main = false)
    (e : Entity) :
    ∃ events, Census env.names false events ∧
      ∃ xs tail, Event.owned e .direct xs tail ∈ events ∧
        xs.head? = some (toString (directNames env.names e).length) ∧
        xs.tail.Perm (directNames env.names e) := by
  have names : (directNames env.names e).Nodup := by
    have unequal (x y : Entity) (ne : x ≠ y) :
        x.name env.names false ≠ y.name env.names false := fun same => ne (ok.distinct unit x y same)
    unfold directNames Entity.targets
    split
    · simp [unequal .take .function (by decide), unequal .take .publish (by decide),
        unequal .function .publish (by decide)]
    · split <;> simp
  obtain ⟨_, events, _, checked⟩ := ok.parsed
  rw [unit] at checked
  exact ⟨events.reverse, checked, checked.direct e names⟩

end Silver.Packages.ProtectedObjects.ScalarWorkers.Report.Graph
