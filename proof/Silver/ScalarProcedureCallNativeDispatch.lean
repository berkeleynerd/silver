module

public import Silver.ScalarProcedureCallNativeCall

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings ApplicationPackages

/-- A resolved procedure returns from Basic_Body immediately, including when
the call or its semicolon fails. An unresolved name stays on the string arm. -/
def attempt (s : Site) (read : ReadInput) : Option ApplicationScan :=
  if s.before.allowProcedureCalls then
    (resolver.eval s.text s.ctx s.catalog s.locals s.before.scan.position).map fun (id, after) =>
      Basic.finish s.text.bytes s.before (run ⟨s, id, after⟩ read)
  else none

def arms (s : Site) (read : ReadInput) (other : BasicKind → Basic.Outcome) : BasicKind → Basic.Outcome
  | .assignment => match attempt s read with
    | none => other .assignment
    | some result => .returned result
  | otherKind => other otherKind

def siteAt (file : OriginalFile) (ctx : Predicate.Native.Context) (catalog : Visibility.Catalog)
    (locals : ProcedureBindings.Metadata) (before : ApplicationScan) : Site :=
  ⟨file.text, ctx.model, catalog, locals, before⟩

def dispatch (file : OriginalFile) (ctx : Predicate.Native.Context) (catalog : Visibility.Catalog)
    (locals : ProcedureBindings.Metadata) (before : ApplicationScan) (scalar : Assignments.Native.Readers file.prefixBytes)
    (read : ReadInput) (other : BasicKind → Basic.Outcome) : ApplicationScan :=
  Basic.dispatchBody ctx catalog scalar before (arms (siteAt file ctx catalog locals before) read other)

theorem dispatch_returned {file ctx catalog locals before scalar read other result}
    (present : before.scan.position ≠ 0) (selected : Basic.kind file.prefixBytes ctx.model before.scan = .assignment)
    (early : attempt (siteAt file ctx catalog locals before) read = some result) :
    dispatch file ctx catalog locals before scalar read other = result := by
  simp only [dispatch, Basic.dispatchBody, present, ↓reduceIte, Basic.selected_kind, selected, arms, early]

attribute [local irreducible] run Resolver.eval

theorem attempt_original {s : Site} {read result} (bound : s.before.scan.position ≤ s.text.bytes.length + 1)
    (returned : attempt s read = some result) (accepted : result.scan.position ≠ 0) :
    s.before.allowProcedureCalls = true ∧ ∃ id after start parsed entries checked,
      HeadAt s.text s.ctx s.catalog s.locals s.before.scan.position id after ∧
      CallAt ⟨s, id, after⟩ read start parsed entries checked (run ⟨s, id, after⟩ read) ∧
      result = {run ⟨s, id, after⟩ read with scan := bodyToken s.text.bytes (run ⟨s, id, after⟩ read).scan (.symbol ";")} ∧
      s.before.scan.position < result.scan.position := by
  unfold attempt at returned
  split at returned
  · rename_i enabled
    obtain ⟨⟨id, after⟩, resolved, rfl⟩ := Option.map_eq_some_iff.mp returned
    let c : Invocation := ⟨s, id, after⟩
    change (Basic.finish s.text.bytes s.before (run c read)).scan.position ≠ 0 at accepted
    unfold Basic.finish at accepted
    dsimp only at accepted
    split at accepted
    · exact False.elim (accepted rfl)
    · rename_i later
      have advance := Nat.lt_of_not_ge later
      have body : (run c read).scan.position ≠ 0 :=
        fixedAfter_nonzero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advance))
      obtain ⟨start, parsed, entries, checked, original⟩ := run_original body
      refine ⟨enabled, id, after, start, parsed, entries, checked, (resolve_iff bound).mp resolved, original, ?_, ?_⟩
      · exact ite_eq_right later
      · change _ < (Basic.finish s.text.bytes s.before (run c read)).scan.position
        simpa only [Basic.finish, later, ↓reduceIte] using advance
  · contradiction

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
