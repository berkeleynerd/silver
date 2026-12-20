# Which occurrence defines the procedure?

## Scope of the comparison

This is a source inspection at `9b96dfa268`. Assume independent Silver
admission for comparisons with production. The [66 tokens](../native/src/defining.adb#L2-L37)
match [source(1)](../../main-capacity-689-20261220/family.py#L2-L17).
Choose Update or Step throughout slots 23, 50 and 59, and X or Sum
throughout 25, 34, 38 and 41. All four combinations satisfy the
[name rules](../../../../language.md#L380-L391). Other legal spellings,
additional declarations and repeated increments can fall outside this grammar.

On admitted inputs matching these templates, the production cursor
equals `Used + 1` at each token boundary. Both check the [alphabet](../../../../src/silver_profile.ads#L4-L35)
of printable ASCII plus HT, CR and LF even inside comments.
[Trivia](../../../../src/silver_output_lexical.adb#L171-L212)
consists of space, HT, CR, LF and `--` comments ending at CR, LF or EOF.
The [probe](../native/src/defining.ads#L16-L50) folds ASCII case and
requires an identifier boundary after [words](../../../../src/silver_output_profile.adb#L435-L464)
and [numbers](../../../../src/silver_scalar_literals.adb#L235-L248).
Keep `:=` and `..` intact. [Success](../native/src/defining.ads#L60-L122)
requires the entire sequence and only trivia thereafter.

## From declaration to report

1. [Local_Procedures](../../../../src/silver_output_profile.adb#L9735-L9744)
   selects the successful direct form for this standalone Main.
   [Declaration order](../../../../src/silver_output_profile.adb#L4339-L4359)
   is Small, the procedure, then Value. The [header](../../../../src/silver_output_profile.adb#L9561-L9595)
   saves slot 23 and starts the formal slice at previous parameter count
   plus one. The [formal step](../../../../src/silver_output_profile.adb#L9007-L9034)
   appends slot 25 as `in out Small` (Integer, 0 through 9).
   The [body reader](../../../../src/silver_output_profile.adb#L9525-L9546)
   checks slot 50 and installs slot 23 with the slice and effects.
   Procedure 1 owns formal 1. Their original one-based half-open spans
   are `[117,123)` and `[125,126)` before padding or renaming.
2. Lean's [current source check](../../../../proof/Silver/ProcedureDeclarationHighSourceChecks.lean#L10-L12)
   selects [CurrentChecked](../../../../proof/Silver/ProcedureDeclarationHighSource.lean#L51-L61).
   The model [appends the formal](../../../../proof/Silver/ProcedureHeaderAdmission.lean#L43-L66)
   and [installs header positions](../../../../proof/Silver/ScalarCallProcedureBodyNative.lean#L80-L109).
   Given form equations, public contracts and acceptance,
   [selected_compile](../../../../proof/Silver/ScalarInitializerSingleCompile.lean#L43-L70)
   relates public metadata to the pre-begin table.
   [Signature projection](../../../../proof/Silver/ProcedureMetadataSemantics.lean#L19-L34)
   retains modes and types and drops names.
3. The [driver](../../../../src/silver.adb#L181-L212) supplies Main's table
   to the [report audit](../../../../src/silver.adb#L437-L459).
   [Mixed_Procedure_Name](../../../../src/silver_library_reports.adb#L5898-L5921)
   relates the [raw](../../../../src/silver_library_reports.adb#L4078-L4084)
   and [projected](../../../../src/silver_library_reports.adb#L1595-L1609)
   lookups. Both require a source within 4,096 bytes and compare the
   [owner prefix Main](../../../../src/silver_application_report_metadata.ads#L193-L217),
   dot and header spelling.
   [Bound_Match](../native/src/defining.adb#L104-L120) requires full byte equality
   and rescans before matching the qualified procedure name. Both tag
   arguments come from one caller value. A consistent formal rename leaves
   the procedure spelling unchanged. The caller must retain the genuine
   report and its immutable original together. [Producer and coverage
   assumptions](../../report-match-699-20261220/dependencies/README.md#what-detects-a-mismatch)
   still apply.

## First integration dependency

Under [#89](https://github.com/berkeleynerd/silver/issues/89) and
[#90](https://github.com/berkeleynerd/silver/issues/90), connect the successful
[full scan](../../../../src/silver_output_profile.adb#L9697-L9722) to these
defining positions and their owning slice across arbitrary permitted trivia.
Preserve failure on malformed suffixes. Production and its [native Lean
domain](../../../../proof/Silver/ProcedureBindingsNativeEquations.lean#L11-L35)
still assume at most 4,096 bytes and [positions through 4,097](../../../../src/silver_output_lexical.ads#L73).
Separate position capacity from [table sizes](../../../../src/silver_procedure_bindings.ads#L13-L28),
the [experimental identifier guard](../../report-match-699-20261220/native/src/spelling.ads#L14-L35)
and [operator budget](../../../../language.md#L2050-L2056) (one of 63 used). The probe
projects neither bounds nor effects and confers no larger-source admission.
