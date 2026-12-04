module

public import Silver.ScalarInitializerMainWalk

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainWalk
open Occurrence Occurrence.Mixed Predicate Compose

def Program.nativeNext (p : Program) (s : Cursor) : ParserState :=
  MainDispatch.declaration p.native p.file.prefixBytes s.parser p.arguments p.library

/-- A positive original Declaration_At result reconstructs the selected
source alternative, carrying its complete native cursor. It supplies the
input to the source-specific callable readers or directly to an object/type
step. -/
theorem Program.nativeChoice {p : Program} {s : Cursor}
    (objects : p.ObjectResults s) (admitted : (p.nativeNext s).position ≠ 0) :
    ∃ choice, p.choose s = some choice ∧
      choice.control (fun r : p.Object s => r.val.control p.file s.parser ((p.scope s).caller p.context s.facts)) =
        p.nativeNext s := by
  have native := MainDispatch.declaration_choice objects
  change p.nativeNext s = MainDispatch.project (MainDispatch.Choice.control
    (fun r : p.Object s => r.val.control p.file s.parser ((p.scope s).caller p.context s.facts))) (p.choose s) at native
  cases read : p.choose s with
  | none => rw [read] at native; exact False.elim (admitted (congrArg ParserState.position native))
  | some choice => rw [read] at native; exact ⟨choice, rfl, native.symm⟩

/-- The native declaration supplies the original source step directly after
its callable alternatives reject; an admitted RHS may itself contain calls.
Each alternative reconstructs its own checks and successor, including any
per-cell value layout. -/
theorem Program.nativeObjectOrType {p : Program} {s : Cursor}
    (objects : p.ObjectResults s) (admitted : (p.nativeNext s).position ≠ 0)
    (functionMiss : (FunctionBodyNative.declaration p.function p.file.prefixBytes s.parser p.arguments).position = 0)
    (procedureMiss : (ProcedureBodyNative.declaration p.procedure p.file.prefixBytes s.parser p.arguments).position = 0) :
    ∃ next row checks, Step p s next row checks ∧ next.parser = p.nativeNext s ∧
      next.functions = s.functions ∧ next.procedures = s.procedures := by
  obtain ⟨choice, selected, result⟩ := p.nativeChoice objects admitted
  cases choice with
  | function next =>
    obtain ⟨eq, positive⟩ := MainDispatch.choose_source selected
    exact False.elim (positive (eq ▸ functionMiss))
  | procedure next =>
    obtain ⟨eq, positive⟩ := MainDispatch.choose_source selected
    exact False.elim (positive (eq ▸ procedureMiss))
  | typeDecl kind next => exact ⟨_, _, _, .typeDecl selected, result, rfl, rfl⟩
  | object r => exact ⟨_, _, _, .object s r selected, result, rfl, rfl⟩

end Silver.ScalarFunctions.Initializers.MainWalk
