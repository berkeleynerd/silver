module

public import Silver.ScalarCallProcedureStatement
public import Silver.ScalarCallProcedureLocality

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
open Packages Predicate Statements ExpressionFunctions

def Payload.footprint (p : Payload) (layout : FrameLayout) (prior : Prefix) : Effects :=
  ⟨p.reads layout prior, globalCells layout (p.outputs.map ScalarProcedures.targetCell)⟩

def Statement.footprint (layout : FrameLayout) (prior : Prefix) : Statement → Effects
  | .localCall _ p => p.footprint layout prior
  | .libraryCall _ p routine => routine.effects.merge (p.footprint layout prior)

def Statement.PackageShape (call : Statement) : Prop := call.payload.PackageShape

/-- Only the earlier routine's hidden writes and its actual copyback targets
can change globals. This holds on every successful raw execution. -/
theorem Statement.run_changes {call : Statement} {ctx env layout before after schema}
    (procedures : env.library.ValidProcedures schema) (matched : call.Matches env)
    (ran : call.run ctx env layout before = some after) :
    ChangesOnly (call.footprint layout env.functions).writes before.shared.globals after.shared.globals := by
  cases call with
  | localCall identity p =>
    obtain ⟨inputs, _, next⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, copied⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨shared, copies, done⟩ := Option.bind_eq_some_iff.mp copied
    cases done
    change ChangesOnly _ _ shared.globals
    rw [outputs_exact copies]
    exact copySharedOutputs_changes layout p.outputs _ before.shared
  | libraryCall identity p routine =>
    obtain ⟨entry, known, _, _, footprint⟩ := matched.2.2
    obtain ⟨inputs, _, next⟩ := Option.bind_eq_some_iff.mp ran
    simp only [known, Option.bind_eq_bind, Option.bind_some] at next
    obtain ⟨⟨globals, result⟩, invoked, returned⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨shared, copies, done⟩ := Option.bind_eq_some_iff.mp returned
    cases done
    change ChangesOnly _ _ shared.globals
    rw [outputs_exact copies]
    have changed := (procedures identity entry known).writes before.world before.shared.globals inputs globals result invoked
    rw [footprint] at changed
    exact changesOnly_sequence changed (copySharedOutputs_changes layout p.outputs _ _)

/-- All explicit inputs use the incoming frames. Hidden reads and writes of
earlier package routines are observed through their source-derived summaries. -/
theorem Statement.run_agrees {call : Statement} {ctx env layout cells left right first second schema}
    (same : Runtime.Agrees cells left right) (valid : env.functions.Valid schema)
    (lf : schema.Fits left.shared.globals) (rf : schema.Fits right.shared.globals)
    (procedures : env.library.ValidProcedures schema) (matched : call.Matches env)
    (shape : call.PackageShape) (covered : (call.footprint layout env.functions).CapturedIn cells)
    (lrun : call.run ctx env layout left = some first) (rrun : call.run ctx env layout right = some second) :
    first.Agrees cells second := by
  cases call with
  | localCall identity p =>
    exact p.local_agrees same valid lf rf shape (fun c h => covered c (Or.inl h)) lrun rrun
  | libraryCall identity p routine =>
    exact p.package_agrees same valid lf rf shape (fun c h => covered.right c (Or.inl h))
      procedures matched.2.2 covered.left lrun rrun

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
