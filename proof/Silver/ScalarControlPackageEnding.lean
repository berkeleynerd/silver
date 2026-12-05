module

public import Silver.ScalarControlPackageReturn
public import Silver.ScalarExpressionFunctionPackageNativeContracts

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Predicate Compose Packages PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageFrameLayout ApplicationPackageSourceEffects EffectSummaries
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers ControlBlocks

/-- The post-output native scan at the point where the actual completion
selects its return or end stop and whether it requires another statement. -/
noncomputable def scanned (file : OriginalFile) (h : PackageHeader) (s : InitializationFrame) : ApplicationScan :=
  tail file file.prefixBytes (bodyContext h s) (input h s) (if h.item.kind = .function then .returnOnly else .endOnly)
    (decide (h.item.kind = .procedure) && !s.initialized) h.catalog {}

theorem body_scan (file : OriginalFile) (reader : BooleanElaboration.Native.Reader) (base : OrdinaryCalls)
    (h : PackageHeader) (s : InitializationFrame) :
    bodyScan (withControl file (sourceCalls reader base)) file.prefixBytes h h.catalog s = scanned file h s := rfl

/-- An ordinary package completion constructs the original checked block and
its optional source return expression. Both the initializer's incoming masks
and the block's entire footprint survive through the common footer into the
newly installed physical routine row. -/
theorem ordinary_block {file : OriginalFile} {globals info s returned arm} {env : Statements.Environment}
    (reader : BooleanElaboration.Native.Reader) (base : OrdinaryCalls) (valid : file.Valid)
    (before : PrefixFacts info env.functions env.library) (locals : env.functions.locals = [])
    (room : info.completed < info.routines.length) (frame : Frame file (packageHeader file.prefixBytes globals info) s)
    (read : let h := packageHeader file.prefixBytes globals info; let c := withControl file (sourceCalls reader base)
      checkedReturn c file.prefixBytes h.catalog h (completionContextOf c.primitives s (decide (h.item.kind = .procedure))) (bodyScan c file.prefixBytes h h.catalog s) = some returned)
    (closed : checkedEnding (withControl file (sourceCalls reader base)) file.prefixBytes globals
      (packageHeader file.prefixBytes globals info) returned = some arm) :
    let h := packageHeader file.prefixBytes globals info
    let out := arm.install h globals
    let effects := (out.info.routineAt out.info.completed).effects out.info
    let static := env.functions.bodies (initialState info.stateSchema)
    let scan := scanned file h s
    ∃ code, BlockAt file h s static env scan code ∧
      Included (code.footprint (layout file.prefixBytes.length h.signature.info (bodyContext h s)) env.functions) effects ∧
      Included (scanEffects h.signature.info (input h s)) effects ∧
      (h.item.kind = .function → ∃ value, ResultAt file h s static env scan code arm value ∧
        ∀ cell ∈ resultCells file h s env.functions value, cell ∈ effects.reads) := by
  let h := packageHeader file.prefixBytes globals info
  let c := withControl file (sourceCalls reader base)
  let scan := scanned file h s
  have terminal : checkedReturn c file.prefixBytes h.catalog h (bodyContext h s) scan = some returned := read
  have capacity := frame.typed.2.2.2.2.1
  obtain ⟨present, kept⟩ := ending_includes capacity terminal closed
  obtain ⟨⟨code, body⟩, _, _⟩ := block_at valid before locals room frame
    (if h.item.kind = .function then .returnOnly else .endOnly) (decide (h.item.kind = .procedure) && !s.initialized) present
  have tables : CompletedTables info h.signature.info := readSignature_tables file.prefixBytes globals info
  have index : h.index - 1 < h.signature.info.routines.length := by
    change info.completed + 1 - 1 < h.signature.info.routines.length
    rw [Nat.add_one_sub_one, tables.lengths.2]
    exact room
  have saved := installed_effects (globals := globals) h arm index
  dsimp only
  rw [saved]
  refine ⟨code, body, body.covered.trans kept, body.incoming.trans kept, ?_⟩
  intro kind
  obtain ⟨same, stored, _⟩ := header_tables (file := file) (globals := globals) before locals room s
  obtain ⟨value, original⟩ := result_at body stored capacity same (c := c) rfl rfl terminal closed kind
  exact ⟨value, original, original.reads⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
