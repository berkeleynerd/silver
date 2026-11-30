module

public import Silver.ScalarExpressionFunctionPackageEffects
public import Silver.ScalarExpressionFunctionPackageLibrary
public import Silver.ApplicationPackageSourceEnvironment
public import Silver.ApplicationPackageEffectBits

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions
open Occurrence Packages ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageCalls (completedEnvironment)

/-- A procedure occupies its physical slot but supplies no scalar body. A
function uses the formal slice, result and parameter domains of that slot. -/
def PackageSlot (info : PackageBindings.Metadata) (item : PackageBindings.Routine) : Option PackageFunction → Prop
  | none => item.kind = .procedure
  | some f => item.kind = .function ∧ f.firstFormal = item.formalFirst ∧
      item.signature info = .function f.signature

def Prefix.PackageSlots (p : Prefix) (info : PackageBindings.Metadata) : Prop :=
  ∀ i slot, p.routines[i]? = some slot → PackageSlot info (info.routineAt (i + 1)) slot

theorem Prefix.empty_packageSlots (info : PackageBindings.Metadata) : ({} : Prefix).PackageSlots info := by
  intro i slot found
  simp at found

theorem Prefix.PackageSlots.transfer {p : Prefix} {before after : PackageBindings.Metadata}
    (prior : p.PackageSlots before) (count : p.routines.length = before.completed)
    (tables : CompletedTables before after) : p.PackageSlots after := by
  intro i slot found
  have inside := (List.getElem?_eq_some_iff.mp found).1
  have apart : i ≠ before.completed := by omega
  have row : after.routineAt (i + 1) = before.routineAt (i + 1) := by
    simp only [PackageBindings.Metadata.routineAt, Nat.add_one_sub_one, List.getD_eq_getElem?_getD,
      tables.otherRoutines i apart]
  rw [row]
  cases slot with
  | none => exact prior i none found
  | some f =>
    obtain ⟨kind, first, signature⟩ := prior i (some f) found
    exact ⟨kind, first, (signature_stable tables.declared _).trans signature⟩

theorem Prefix.PackageSlots.append {p : Prefix} {info : PackageBindings.Metadata} {next : Option PackageFunction}
    (prior : p.PackageSlots info) (last : PackageSlot info (info.routineAt (p.routines.length + 1)) next) :
    (p.appendRoutine next).PackageSlots info := by
  intro i slot found
  change (p.routines ++ [next])[i]? = some slot at found
  by_cases earlier : i < p.routines.length
  · rw [List.getElem?_append_left earlier] at found
    exact prior i slot found
  · have inside := (List.getElem?_eq_some_iff.mp found).1
    simp only [List.length_append, List.length_singleton] at inside
    have same : i = p.routines.length := by omega
    subst i
    have equal : next = slot := by simpa using found
    exact equal ▸ last

private theorem summary_eq {info : PackageBindings.Metadata} {item : PackageBindings.Routine} {f : PackageFunction}
    (signature : item.signature info = .function f.signature)
    (reads : info.effectCells item.mayRead = f.reads) (writes : info.effectCells item.mayWrite = []) :
    signatureEffects info item = ⟨.function f.signature, f.effects⟩ := by
  simp only [signatureEffects, PackageBindings.Routine.effects, signature, reads, writes, PackageFunction.effects]

private theorem finished_slot (h : PackageHeader) (file : OriginalFile) (prior : Prefix)
    (globals : Compose.ParserState) (body : CheckedBody) (inputs : List InputBinding) (seeds : List LocalInitializer)
    (kind : h.item.kind = .function) :
    let reads := (h.bodyReads body).stateReads
    let info := (h.finish globals body.after reads).info
    let item := h.finishedItem body.after reads
    let f := h.function file prior body inputs seeds
    PackageSlot info item (some f) ∧ signatureEffects info item = ⟨.function f.signature, f.effects⟩ := by
  let reads := (h.bodyReads body).stateReads
  let info := (h.finish globals body.after reads).info
  let item := h.finishedItem body.after reads
  have signature : item.signature info = .function h.valueSignature := by
    simp only [PackageBindings.Routine.signature, item, PackageHeader.finishedItem, kind]
    rfl
  have unused : info.effectCells PackageBindings.emptyStateSet = [] := by
    simp [PackageBindings.Metadata.effectCells, ApplicationPackageEffects.emptyStateSet_get]
  exact ⟨⟨kind, rfl, signature⟩, summary_eq (f := h.function file prior body inputs seeds) signature
    (finished_reads h globals body.after reads) unused⟩

/-- The checked completion appends one entry to the native and ordinary
callable environments, preserving the interfaces of the existing prefix. -/
theorem readPackageCompletion_tables {file : OriginalFile} {grammars globals info out} {prior : Prefix}
    (started : file.first ≤ globals.position)
    (grammatical : let h := packageHeader file.prefixBytes globals info
      (grammars h.context h.catalog).Original (callerAt h.context))
    (count : prior.routines.length = info.completed) (slots : prior.PackageSlots info)
    (completed : readPackageCompletion file grammars globals info prior = some out)
    (library : RoutineLibrary) (members : library.effects = completedEnvironment info)
    (inputs : List InputBinding) (seeds : List LocalInitializer) :
    let h := packageHeader file.prefixBytes globals info
    ∃ body, readPackage file grammars globals info prior = some body ∧
      let f := h.function file prior body inputs seeds
      (prior.appendRoutine (some f)).PackageSlots out.info ∧
      (f.extend info.stateSchema library).effects = completedEnvironment out.info := by
  obtain ⟨body, parsed, rfl⟩ := Option.map_eq_some_iff.mp completed
  let h := packageHeader file.prefixBytes globals info
  have eligible : h.Eligible file.prefixBytes info := (readPackage_source started grammatical parsed).1
  let reads := (h.bodyReads body).stateReads
  let result := h.finish globals body.after reads
  have fields := finish_package_fields eligible body.after reads
  have states : result.info.states = info.states := readSignature_states file.prefixBytes globals info true
  have last := finished_slot h file prior globals body inputs seeds eligible.2.2.2.2.1
  refine ⟨body, parsed, (slots.transfer count fields.2.2.2.2).append ?_, ?_⟩
  · rw [count, fields.2.2.2.1]
    exact last.1
  · rw [appended_environment fields.2.2.2.2 states fields.2.1 eligible.1, fields.2.1, fields.2.2.2.1, last.2]
    change library.effects ++ [_] = completedEnvironment info ++ [_]
    rw [members]

end Silver.ScalarFunctions.ExpressionFunctions
