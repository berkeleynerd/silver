module

public import Silver.ProtectedApplicationBasicOriginal
public import Silver.ScalarControlApplicationSourceReading
public import Silver.ScalarWorkerBasicAcquisition

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ApplicationPackages
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.ExpressionFunctions
open ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open ConditionNative.Reached

theorem action_fallback {file : OriginalFile} (site : BasicStatement.Site file)
    (h : PackageHeader) (locked : h.inAction = true) (catalog : site.catalog = h.catalog) :
    read site = copyBody site.before site.read := by
  have same : frame site = {frame site with catalog := h.catalog} := by rw [← catalog]; rfl
  unfold read
  rw [same, action_catalog h locked]
  rfl

/-- The action header selects the fallback for every input, including a
rejected leaf. Its complete native implementation preserves acquisition. -/
theorem action_basic_total {file : OriginalFile} (p : Ordinary.OriginalBody file) (scope : Ordinary.Scope)
    (before : ApplicationScan) (h : PackageHeader) (locked : h.inAction = true)
    (catalog : scope.catalog = h.catalog) :
    read (p.site scope before) = Application.basic p scope before := by
  rw [action_fallback _ h locked catalog]
  unfold copyBody Application.basic
  rw [← (p.site scope before).read_acquisition]
  rfl

/-- The complete wrapper specializes to the existing ordinary leaf reader
only at the action header's actual catalogue. Both outer fields are retained,
and the source-derived ordinary leaf supplies their preservation equations. -/
theorem action_basic {file : OriginalFile} (p : Ordinary.OriginalBody file) (scope : Ordinary.Scope)
    (before : ApplicationScan) (h : PackageHeader) (locked : h.inAction = true)
    (catalog : scope.catalog = h.catalog) (_entry : p.Entry scope before)
    (_accepted : (read (p.site scope before)).scan.position ≠ 0) :
    read (p.site scope before) = Application.basic p scope before :=
  action_basic_total p scope before h locked catalog

/-- An accepted current wrapper in an action has the original source-tree
trace and executable composition already consumed by action completion. The
catalogue equation comes from the package header, not a disabled-branch axiom. -/
theorem action_source {file : OriginalFile} (p : Ordinary.OriginalBody file) (scope : Ordinary.Scope)
    (before : ApplicationScan) (h : PackageHeader) (locked : h.inAction = true)
    (catalog : scope.catalog = h.catalog) (entry : p.Entry scope before)
    (selected : Application.select scope before = .basic)
    (accepted : (read (p.site scope before)).scan.position ≠ 0) :
    ∃ code, SourceTree.Trace (Application.sourceStep p) (.statement scope before) code ∧
      Application.SourceBlock p scope before.allowProcedureCalls before (read (p.site scope before)) code := by
  have same := action_basic p scope before h locked catalog entry accepted
  rw [same] at accepted ⊢
  exact Application.source_basic entry selected accepted

/-- The source-selected action guard also specializes the complete wrapper
over the physical Basic_Body worker. Getter/procedure callbacks remain total
parameters here because this actual catalogue never invokes them. -/
theorem action_worker {file : OriginalFile} (site : BasicStatement.Site file) (lib : PhysicalLibrary)
    (h : PackageHeader) (locked : h.inAction = true) (catalog : site.catalog = h.catalog)
    (calls : Calls) (selected : calls.basic = basicRead lib.toPhysicalWorkers site)
    (model : site.sources.model [] site.ctx.model = site.ctx.model.flow)
    (first : file.first ≤ site.before.scan.position) (bounded : site.before.scan.position ≤ file.prefixBytes.length + 1)
    (inputs : Procedure.Calls lib site) (subscript : (statementFrame site indexPolicy).Agreement lib)
    (source : BasicStatement.Original site site.read) :
    implementation.eval calls (frame site) = site.read := by
  have same : frame site = {frame site with catalog := h.catalog} := by rw [← catalog]; rfl
  rw [same, action_catalog h locked, selected, basic_statement site lib model first bounded inputs subscript]
  exact original_body_copy source

end Silver.Packages.ProtectedObjects.ApplicationBasic
