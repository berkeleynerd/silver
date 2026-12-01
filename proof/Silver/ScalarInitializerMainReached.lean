module

public import Silver.ScalarInitializerMainExecution
public import Silver.ScalarInitializerMainNativeValidity
public import Silver.ScalarInitializerMainProcedureCatalog

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions MainWalk

/-- Both declaration tables and the native parser domain travel together from
the outer invocation. A routine reader can rely on them only at a reached state. -/
structure NativeFrame (p : MainWalk.Program) (s : MainWalk.Cursor) : Prop where
  valid : Expressions.ValidState p.file.prefixBytes s.parser
  functions : MainCatalog.At p.file.prefixBytes p.library s.parser s.functions
  procedures : MainCatalog.ProcedureTable s.parser s.procedures

theorem NativeFrame.next {p : MainWalk.Program} {s next row checks} (prior : NativeFrame p s)
    (parsed : Step p s next row checks) (before : Ready p s) (after : Ready p next)
    (bound : next.parser.position ≤ p.file.prefixBytes.length + 1) : NativeFrame p next :=
  ⟨stepValid parsed prior.valid before after bound, MainCatalog.step parsed prior.functions,
    MainCatalog.procedureStep parsed prior.valid prior.functions.known prior.procedures⟩

/-- Recover all source and obligation rows using only the entry parser and
its earlier declarations. The same native frame reaches the executable body. -/
theorem reachedElaboration {p : MainWalk.Program} {args : Inputs} (file : p.file.Valid) (entry : args.Fits p.context)
    (routines : ∀ s : MainWalk.Cursor, p.file.first ≤ s.parser.position → s.parser.position ≤ p.file.prefixBytes.length + 1 →
      Ready (PhysicalText.mainProgram p) s → NativeFrame (PhysicalText.mainProgram p) s → Callables (PhysicalText.mainProgram p) s)
    (fuel : Nat) {s : MainWalk.Cursor} {stores : Stores} (first : p.file.first ≤ s.parser.position)
    (bound : s.parser.position ≤ p.file.prefixBytes.length + 1) (ready : Ready (PhysicalText.mainProgram p) s)
    (fit : s.facts.Fits args stores) (frame : NativeFrame (PhysicalText.mainProgram p) s)
    (success : (scan (PhysicalText.objectReaders p.file) (PhysicalText.mainProgram p) fuel (Cursor.state s)).control.position ≠ 0) :
    ∃ final rows checks, Cursor.state final = scan (PhysicalText.objectReaders p.file) (PhysicalText.mainProgram p) fuel (Cursor.state s) ∧
      NativeFrame (PhysicalText.mainProgram p) final ∧ Ready (PhysicalText.mainProgram p) final ∧
      ObjectElaboration p.file p.context s.facts args stores ⟨final.parser, final.facts, rows⟩ checks ∧
      ∀ d ∈ rows, d.site.unit = p.file.kind ∧ s.parser.position - (p.file.first - 1) ≤ d.site.span.first := by
  let q := PhysicalText.mainProgram p
  have readers (k : MainWalk.Cursor) (start : p.file.first ≤ k.parser.position) (last : k.parser.position ≤ p.file.prefixBytes.length + 1)
      (seed : Ready q k) (table : NativeFrame q k) : OperandInputs (PhysicalText.objectReaders p.file) q k ∧ Callables q k :=
    ⟨PhysicalText.mainOperands file seed.objects (MainCatalog.At.matched (p := p) (s := k) table.functions) start last,
      routines k start last seed table⟩
  obtain ⟨final, rows, checks, path, physical, finished⟩ := recoverWithDomain (p := q) (invariant := NativeFrame q) file entry readers
    (fun parsed before after last prior => prior.next parsed before after last) fuel first bound ready fit frame success
  obtain ⟨done, result, locations⟩ := path.elaboration file first bound ready entry fit
  exact ⟨final, rows, checks, physical, finished, done, result, locations⟩

end Silver.ScalarFunctions.Initializers.MainPhysical
