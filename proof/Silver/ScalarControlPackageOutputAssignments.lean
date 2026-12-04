module

public import Silver.ScalarControlPackageOutputStorage
public import Silver.ScalarOutputPrefixAssignments

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Predicate Packages PackageBindings ApplicationPackageFrameLayout ApplicationPackageObjectRows
open ApplicationPackageFormalStorage ApplicationPackageBodies ApplicationPackageInitializers ExpressionFunctions.PackageNative Initializers

/-- The defining byte identifies storage even when hiding has compacted the
parser's table. Integer and Boolean objects occupy separate stores. -/
def outputCell (row : OutputPrefix.Row) : Cell :=
  match row.formal.kind with
  | .integer => .integer row.formal.first
  | .boolean => .boolean row.formal.first

private theorem slot_apart (bound : Nat) (info : Metadata) (kind : ScalarKind) (rows : List Row)
    (slot name : Nat) (within : name ≤ bound) (apart : ∀ row ∈ rows, row.first ≠ name) :
    slotAddress bound info kind rows slot ≠ .local name := by
  unfold slotAddress
  split
  · rename_i live
    have active : slot - 1 < rows.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem active, Option.getD_some]
    unfold rowAddress
    split
    · intro impossible; cases impossible
    · intro equal
      exact apart _ (List.getElem_mem _) (Address.local.inj equal)
  · intro equal
    have := Address.local.inj equal
    omega

private theorem formal_apart {s : InitializationFrame} {info : Metadata} {formals : List Formal}
    (visible : LocalFrame info.states formals s.frame) {bound} (bounded : s.frame.position ≤ bound + 1)
    {f : Formal} (member : f ∈ formals) (cell : Cell) :
    (layout bound info (context s)).place cell ≠ .local (formalInput f).target := by
  have before := visible.outputBefore f member
  have small : f.bodyName.first ≤ bound := by omega
  have rows := context_rows (⟨s.frame, false, false⟩ : ScanResult)
  have i : scalarRows (context s) = integerRows s.frame := rows.1
  have b : booleanRows (context s) = flagRows s.frame := rows.2
  cases cell with
  | integer slot =>
    have apart := slot_apart bound info .integer (integerRows s.frame) slot f.bodyName.first small
      (fun r hr => visible.scalarApart r hr f member)
    simp only [FrameLayout.place, layout, i, formalInput]
    split
    · cases f.kind <;> simp
    · rename_i address placed
      cases kind : f.kind <;> simp_all
  | boolean slot =>
    have apart := slot_apart bound info .boolean (flagRows s.frame) slot f.bodyName.first small
      (fun r hr => visible.flagApart r hr f member)
    simp only [FrameLayout.place, layout, b, formalInput]
    split
    · cases f.kind <;> simp
    · rename_i address placed
      cases kind : f.kind <;> simp_all

private theorem state_preserved (runtime : Statements.Runtime) (layout : FrameLayout) (cell : Cell)
    (value : ScalarFunctions.Value) (apart : ∀ other, layout.place other ≠ .local cell) :
    (OutputPrefix.writeLocal runtime cell value).state layout = runtime.state layout := by
  have equal : (runtime.shared.write (.local cell) value).view layout = runtime.shared.view layout := by
    apply frame_ext
    intro other
    rw [SharedState.view_read, SharedState.view_read, SharedState.read_write_other (apart other)]
  unfold Statements.Runtime.state OutputPrefix.writeLocal
  simp only [equal]

private theorem package_install (rows : List OutputPrefix.Row) (formals : List Formal)
    (matched : rows.map OutputPrefix.Row.formal = formals.map outputFormal)
    (values : List ScalarFunctions.Value) (runtime : Statements.Runtime) :
    OutputPrefix.install outputCell rows values runtime = bindOutputs formals values runtime := by
  induction rows generalizing formals values runtime with
  | nil =>
    cases formals <;> simp_all [OutputPrefix.install, bindOutputs, bindInputs]
  | cons row rows ih =>
    cases formals with
    | nil => simp at matched
    | cons f fs =>
      obtain ⟨head, tail⟩ := List.cons.inj matched
      have target : outputCell row = (formalInput f).target := by
        simp only [outputCell, head, outputFormal, formalInput]
        cases f.kind <;> rfl
      cases values with
      | nil => rfl
      | cons value vs =>
        simp only [OutputPrefix.install, ih fs tail, target]
        rfl

/-- Through the entire written sequence the fixed package read layout cannot
name the local storage of an output. Its globals and its non-scalar inputs are
also preserved. Thus even nested calls that read private state receive the
same arguments and the same captured globals. -/
theorem OutputsAt.sequential_eq {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out)
    (visible : LocalFrame info.states (chosen true info indices) s.frame)
    (bounded : s.frame.position ≤ file.prefixBytes.length + 1) (bodies : Bodies) (runtime : Statements.Runtime) :
    let view := layout file.prefixBytes.length info (context s)
    OutputPrefix.execute s.frame 0 bodies view outputCell rows runtime =
      (OutputPrefix.evaluate s.frame 0 bodies (runtime.state view) rows).map
        (fun values => bindOutputs (chosen true info indices) values runtime) := by
  let view := layout file.prefixBytes.length info (context s)
  have disjoint (written : OutputPrefix.Row) (present : written ∈ rows) (cell : Cell) :
      view.place cell ≠ .local (outputCell written) := by
    have placed : written.formal ∈ rows.map OutputPrefix.Row.formal := List.mem_map_of_mem present
    rw [source.formals] at placed
    obtain ⟨f, member, matched⟩ := List.mem_map.mp placed
    have target : outputCell written = (formalInput f).target := by
      simp only [outputCell, ← matched, outputFormal, formalInput]
      cases f.kind <;> rfl
    rw [target]
    exact formal_apart visible bounded member cell
  change OutputPrefix.execute s.frame 0 bodies view outputCell rows runtime = _
  rw [OutputPrefix.execute_eq_evaluate]
  · exact congrArg (fun f => Option.map f (OutputPrefix.evaluate s.frame 0 bodies (runtime.state view) rows))
      (funext fun values => package_install rows _ source.formals values runtime)
  · intro written member rhs _ initial v
    unfold OutputPrefix.Row.valueIn
    rw [state_preserved initial view (outputCell written) v (disjoint written member)]

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
