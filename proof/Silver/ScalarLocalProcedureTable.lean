module

public import Silver.ScalarProcedureInvocation

@[expose] public section

namespace Silver.ScalarProcedures
open ScalarFunctions (Value ArgumentsFit)

/-- Each slot belongs to a completed local declaration. The partial evaluator
returns its formal cells and events together, including for signatures with
no output formals. -/
structure LocalEntry where
  signature : Signature
  summary : ProcedureEffects.Summary
  run : World → List Value → Option Return

def LocalEntry.Valid (entry : LocalEntry) : Prop :=
  ∀ world, world.Fits → ∀ inputs, ArgumentsFit (inputTypes entry.signature.formals) inputs →
    ∃ result, entry.run world inputs = some result ∧ result.Fits (outputTypes entry.signature.formals) entry.summary world

structure LocalTable where
  entries : List LocalEntry := []

def LocalTable.signatures (table : LocalTable) : Signatures := table.entries.map LocalEntry.signature

def LocalTable.entry (table : LocalTable) (identity : Nat) : Option LocalEntry :=
  if identity = 0 then none else table.entries[identity - 1]?

def LocalTable.invoke (table : LocalTable) (identity : Nat) (world : World) (inputs : List Value) : Option Return :=
  (table.entry identity).bind fun procedure => procedure.run world inputs

def LocalTable.Valid (table : LocalTable) : Prop := ∀ entry ∈ table.entries, entry.Valid

def LocalTable.empty : LocalTable := {}

theorem LocalTable.empty_valid : LocalTable.empty.Valid := by
  intro entry absent
  cases absent

def LocalTable.append (table : LocalTable) (entry : LocalEntry) : LocalTable :=
  ⟨table.entries ++ [entry]⟩

@[simp] theorem LocalTable.append_signatures (table : LocalTable) (entry : LocalEntry) :
    (table.append entry).signatures = table.signatures ++ [entry.signature] := by
  simp [append, signatures]

theorem LocalTable.append_valid {table : LocalTable} (prior : table.Valid) {next : LocalEntry}
    (valid : next.Valid) : (table.append next).Valid := by
  intro entry member
  rcases List.mem_append.mp member with earlier | newest
  · exact prior entry earlier
  · exact List.mem_singleton.mp newest ▸ valid

theorem LocalTable.append_entry (table : LocalTable) (next : LocalEntry) :
    (table.append next).entry (table.signatures.length + 1) = some next := by
  simp [append, signatures, entry]

theorem LocalTable.entry_signature (table : LocalTable) (id : Nat) :
    (table.entry id).map LocalEntry.signature = lookup table.signatures id := by
  by_cases zero : id = 0 <;> simp [entry, lookup, signatures, zero, List.getElem?_map]

theorem LocalTable.keeps_entry {table : LocalTable} {id : Nat} {earlier : LocalEntry}
    (known : table.entry id = some earlier) (next : LocalEntry) :
    (table.append next).entry id = some earlier := by
  have positive : id ≠ 0 := by intro zero; simp [entry, zero] at known
  simp only [append, entry, positive, ↓reduceIte] at known ⊢
  exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp known).1).trans known

theorem LocalTable.invocation {table : LocalTable} (valid : table.Valid) {id : Nat} {entry : LocalEntry}
    (known : table.entry id = some entry) {world : World} (permitted : world.Fits)
    {inputs : List Value} (args : ArgumentsFit (inputTypes entry.signature.formals) inputs) :
    ∃ result, entry.run world inputs = some result ∧ table.invoke id world inputs = some result ∧
      result.Fits (outputTypes entry.signature.formals) entry.summary world := by
  have positive : id ≠ 0 := by intro zero; simp [LocalTable.entry, zero] at known
  have index : table.entries[id - 1]? = some entry := by simpa only [LocalTable.entry, positive, ↓reduceIte] using known
  obtain ⟨result, ran, fits⟩ := valid entry (List.mem_of_getElem? index) world permitted inputs args
  exact ⟨result, ran, by simp only [invoke, known, Option.bind_some, ran], fits⟩

end Silver.ScalarProcedures
