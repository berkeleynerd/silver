# What gives Main.Update its identity?

**The next step is to derive procedure and formal metadata from the
larger original.** A span can select the right six letters from
[`end Update` or the call](../../main-capacity-689-20261220/family.py#L2-L17).
The declaration reader establishes which occurrence defines the procedure.
The [Oracle](../../../../oracle.md#L9-L14) also requires proof
and compilation of that same original.

## Production path for the guarded increment

1. The [driver](../../../../src/silver.adb#L775-L804) rejects more than 4,096 bytes
   before proof. [Local_Procedures](../../../../src/silver_output_profile.adb#L9735-L9767)
   repeats the [bounded scan](../../../../src/silver_output_profile.adb#L9697-L9709)
   over the same bytes.
   The [header](../../../../src/silver_output_profile.adb#L9561-L9595)
   locates the defining name and starts a formal slice. The parser appends
   [X, its bounds and mode](../../../../src/silver_output_profile.adb#L9007-L9029),
   then [the procedure](../../../../src/silver_output_profile.adb#L9525-L9546)
   after checking the body and closing name.
2. The [driver](../../../../src/silver.adb#L181-L212) selects assigned output,
   Main's direct uses and those of its procedures. The [context](../../../../src/silver_application_report_metadata.ads#L35-L59)
   leaves package handling disabled, yielding the [prefix Main](../../../../src/silver_application_report_metadata.ads#L193-L217)
   and [main.adb](../../../../src/silver_application_report_metadata.ads#L253-L258).
   Having one procedure selects [no inlining](../../../../src/silver.adb#L276-L283).
3. [Read_Proof](../../../../src/silver.adb#L437-L459) audits the projected
   report. The [reader](../../../../src/silver_report_reader.ads#L22-L38)
   consumes the raw stream to EOF, replacing selected [`check_tree` values](../../../../src/silver_report_projection_structure.ads#L70-L110)
   with `{}`. [Static contracts](../../../../src/silver_report_projection_audit.ads#L5-L27)
   connect the raw policy to [executable acceptance](../../../../src/silver_library_reports.ads#L125-L130).
   Both [projected](../../../../src/silver_library_reports.adb#L1595-L1609)
   and [raw](../../../../src/silver_library_reports.adb#L4078-L4084) comparisons
   reject empty or out-of-range spans and require the entire source to
   fit 4,096 bytes. [Mixed_Procedure_Name](../../../../src/silver_library_reports.adb#L5898-L5921)
   relates their lookups.
4. The [report key](../../../../src/silver_library_reports.adb#L1795-L1810)
   selects an entity. [ASCII case folding](../../../../src/silver_library_reports.adb#L1469-L1480)
   and the [procedure search](../../../../src/silver_library_reports.adb#L1627-L1647)
   resolve its qualified name to a declaration ordinal.

## What detects a mismatch?

* **Wrong name or missing coverage.** [Production](../../../../src/silver_library_reports.adb#L7777-L7811)
  requires completed analysis, approved dependencies, [unique coverage](../../../../src/silver_library_reports.adb#L3599-L3606)
  and a match for every [declared procedure](../../../../src/silver_library_reports.adb#L3446-L3479).
  X is `in out`, so it needs no [`out` initialization witness](../../../../src/silver_library_reports.adb#L2018-L2045).
* **Shifted location or missing addition.** Production requires a
  [single positive declaration location](../../../../src/silver_library_reports.adb#L1427-L1453)
  in `main.adb`. A [zero expected offset](../../../../src/silver_library_reports.adb#L1368-L1403)
  bypasses exact position lookup here. [Proof rows](../../../../src/silver_library_reports.adb#L2976-L3001)
  require an allowed rule, `info`, `prover`, a positive primary location in
  `main.adb` and no suppression or justification.
  The [ordinary branch](../../../../src/silver_library_reports.adb#L2560-L2562)
  accepts [Main or an admitted local](../../../../src/silver_library_reports.adb#L1150-L1158)
  without binding the row to the addition or checking agreement with
  `check_*`. The policy allows an [empty proof array](../../../../src/silver_library_reports.adb#L3226-L3255)
  after static elimination. By itself it cannot detect an omitted check for `+`.
  The [offline audit](../../../../scripts/check_evidence.py#L3019-L3031)
  checks agreement with SARIF and totals. The [family replay](../../main-capacity-689-20261220/replay.py#L69-L107)
  additionally checks Update's declaration, exact owner, both locations,
  count, labels and split results.
* **Stale evidence.** The driver [writes and compares](../../../../src/silver.adb#L616-L654)
  snapshots in a fresh workspace and [rechecks them after proof and build](../../../../src/silver.adb#L686-L756).
  This catches changes present at those reads. A matching name cannot authenticate a
  stale report. Production assumes
  [stable files and a genuine producer](../../../trusted-boundary.md#L1612-L1618).
  [Direct replay](../../project-discovery-693-20261220/check.py#L125-L160)
  checks originals and manifests. [Different originals](../../main-capacity-689-20261220/README.md#L34-L38)
  can share an ALI checksum, model and object.

## What must change beyond the comparison?

With [leading padding](../../main-capacity-689-20261220/family.py#L21-L30)
to 4,097 bytes, the one-based half-open spans for Update and X are
`[3930,3936)` and `[3938,3939)`. At 65,536 they are `[65369,65375)` and
`[65377,65378)`. Only the first pair fits [Literal_Position](../../../../src/silver_output_lexical.ads#L71-L74).
The [tables](../../../../src/silver_procedure_bindings.ads#L13-L52)
hold 141 procedures and 585 formals. [Lean native domains](../../../../proof/Silver/ProcedureBindingsNativeEquations.lean#L11-L35)
also cap positions at 4,097. For a one-based source, guard
`1 ≤ First < After` before testing `After - 1 ≤ length` to avoid
overflow. The position type still needs room for the exclusive end.
Preserve the
[formal slice](../../../../src/silver_procedure_bindings.ads#L62-L82) and defining unit.
[Formal advisories](../../../../src/silver_library_reports.adb#L2122-L2146),
[package spans](../../../../src/silver_application_units.ads#L6-L27),
[exact site lookup](../../../../src/silver_application_report_metadata.adb#L5-L37)
and [five-digit coordinates](../../../../src/silver_library_reports.adb#L1330-L1366)
need separate treatment where used. The [projected report limit](../../../../src/silver_library_reports.ads#L17-L21)
is 256 MiB. Treat [identifier length](../../../../language.md#L385-L391),
[String values and operator count](../../../../language.md#L2027-L2055) separately.

Lean links [table operations](../../../../proof/Silver/ProcedureBindingsSourceBridge.lean#L18-L47)
and [catalogue signatures and count](../../../../proof/Silver/ProcedureMetadataSourceBridge.lean#L11-L50)
under interpreted source and native scanner contracts. The [signatures](../../../../proof/Silver/ProcedureMetadataSemantics.lean#L19-L34)
retain formal modes and types. The [shared policy](../../../../proof/Silver/StaticTaskPolicySource.lean#L1060-L1066)
includes procedure spelling in a [copied source region](../../../../proof/Silver/StaticTaskPolicyPieces.lean#L10-L18)
from character offset 71,935 up to 88,005 exclusive.
[Source equality](../../../../proof/Silver/StaticTaskPolicySource.lean#L1122-L1128) alone
cannot validate the comparison. Lean proves [mathematical discharge](../../../../proof/Silver/Current.lean#L118-L129).
The [pipeline](../../../../proof/Silver/Current.lean#L324-L337) assumes
[faithful generation and completion](../../../../proof/Silver/Current.lean#L240-L269).
Physical coverage still requires the trusted producer.
