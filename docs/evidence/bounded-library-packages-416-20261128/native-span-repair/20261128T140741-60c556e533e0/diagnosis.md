# Interrupted native compiler checkpoint

On Linux x86-64 the six-worker GNATprove command entered its native phase at 14:07:49 UTC on 2026-11-28. The last passive observation at 14:58:59 counted 30 readable unit reports. By 15:00:23 the managed driver and GNATprove processes had disappeared. The six raw ledger events end at native phase start. The original shell session became unavailable. At 15:04:44 all four monitored driver and surviving solver PIDs were absent. The managed registry classified the run as interrupted and inactive and recorded zero reserved workers out of eight. The native exit status, audit result, final execution duration and cause of interruption are unknown. [Monitor record](monitor-observation.md) · [Managed release](monitor-managed-release.json)

## Preserved evidence

The 428-member archive has SHA-256 `ed12847129bd0da66d8cd40b7965537d22c83772177eacbb28e5f18289833b8e`. Every member's size and digest, all 13 monitor-indexed artifacts, all 2,671 prepared inputs and all 12 tool binaries were independently rechecked. The 154 tracked native inputs also match their Git blobs at both the repaired source commit `7febe95acc` and primary integration commit `e51fd8ae2d`. All 12 primary binaries match. Across the installations, 2,637 of the 2,641 shared input paths are byte-identical. The two generated Ada files with different literal checkout paths compare equal after normalizing those paths. The Alire settings file and one shared crate index entry differ. Thirty further index entries occur only in the private installation. [Archive manifest](partial-retained-files.json) · [Independent verification](independent-partial-verification.json) · [Primary comparison](primary-inputs-after-disappearance.json)

The report snapshot covers 30 of 81 compiler units in the captured sources. All 30 match the live report bytes after worker release. They contain 218 entities with full SPARK coverage, 48 with specification coverage, 295 flow rows and 3,445 proof rows. Each report records completed unit analysis with empty skip and assumption-pragma lists. The `silver_output_profile` and `silver_scalar_expressions` unit reports had yet to appear. The nine earlier whole-helper successes remain the evidence for the eight original span obligations. [Unit coverage](partial-unit-coverage.json)

Of the 269 archived report-directory files, 268 still matched after release. The remaining file, `why3MKBFLu`, was empty at archive capture. At 15:02 the surviving Z3 process held an inherited descriptor for that file. It acquired a 70-byte file-cache client index-check exception at 15:03:38, after both managing processes had disappeared. The complete event ledger and all 30 unit reports match the captured originals. The exception identifies a later wrapper diagnostic. The lost command's exit and the cause of the earlier disappearance remain unknown. [Post-disappearance output](post-disappearance-wrapper-output.log) · [Byte comparison](independent-partial-verification.json)

## Six unresolved flow and proof rows

The following diagnoses refer to the exact captured `silver.adb` with SHA-256 `ecc4f057eea31ad757900860e0f64661d29caf485d8ec0d90d3e302f11e85a26`. The proposed edits are hypotheses for the next proof round. [Raw rows, entity declarations and check trees](partial-unresolved-rows.json)

| Whole entity and declaration | Diagnostic | Source diagnosis and next candidate |
| --- | --- | --- |
| `Silver.Lower_Name`, line 74 | Two medium `UNINITIALIZED` flow rows at 88:36 and 91:14 | `Result` starts uninitialized. The loop writes each element before the prefix invariant reads it, but flow analysis reports imprecise initialization at 86 and cannot establish initialization of the prefix or returned array. A complete, one-based iterated array aggregate can construct each lowercase character directly and preserve the existing pointwise postcondition for arbitrary input bounds, including empty strings. |
| `Silver`, line 21 | Medium `VC_PRECONDITION` at 705:44 | `Silver_Runtime.Argument (2)` returns an unconstrained String. After the existing `Valid_Path` guard it has 1–4,096 NUL-free characters, but its first index remains unconstrained in the imported contract. `Sibling_Prefix` requires first index 1. Slide the validated path into a local `String (1 .. Name'Length)` before this call. This copies the same bytes for every allowed input bound. The image adapter already uses this pattern. |
| `Silver.Compile.B_3.Publish`, line 440 | Three low `VC_RANGE_CHECK` rows at 483:52, 484:43 and 485:44 | `Publish` concatenates labels with the package specification, body and report paths. Its precondition supplies bounds for the ordinary output paths only. The caller at 519–525 already validates each package path and returns on failure. Carry the three established `Valid_Path` facts into the existing proof-only precondition when `Package_Mode` holds. The longest label then has 23 characters and its concatenation is bounded by 4,119. |

At each of the four proof locations the unresolved fragment had a 60-second Z3 timeout, a 60-second Alt-Ergo timeout and an unknown CVC5 result. A CVC5 counterexample attempt also returned unknown. The three concatenation rows each include a separate fragment with valid results. The two initialization rows come from the flow analyzer. The captured native log reproduces these six messages. Among 34 per-unit stderr files the six messages and seven flow warnings occur in the driver's stderr.

## Seven compiler flow warnings

All seven `INEFFECTIVE` rows belong to `Silver.Compile` at line 114. At 575, `Read_Package_Proof` leaves the enclosing `Report_Last`, `Report_Read` and `Report_Too_Long` set, and `Read_Proof` repopulates them for Main. At 608 and 628, `Same_Package_Sources` leaves the enclosing `Observed` and `Observed_Last` set before the next Main-source reread. The existing advisory rule in `scripts/check_evidence.py` applies to application reports. [Raw flow warnings](partial-warning-rows.json)

The package-report helper at line 314 can own its last/read/too-long scalars and keep using the existing shared report buffer. The package-source helper at line 271 can own its 4,096-character scratch buffer and length. Its two independent rereads and the stored exact-byte and success facts remain part of the proof. These candidate changes keep the outputs consumed by the caller and give transient values their actual lifetime.

## Advisory origins

The 1,972 raw `warn_error` records include 1,858 pinned big-integer validity notes, 55 recursive-contract or numeric-variant notes, 45 informational records, 13 arithmetic reassociation advisories and one array-initialization advisory. The independent check matched every big-integer validity record to the current rule and confirmed both owned vendor-sequence sources. It also checked each advisory origin against the frozen compiler policy. [Exact rows](partial-warn-error-rows.json) · [Origin comparison](independent-partial-verification.json)

Twelve reassociation records fall outside the compiler's per-unit source map. Seven occur in `silver.spark` and five in `silver_application_units.spark`. Some reference the same imported declaration. The underlying nine expression locations are as follows.

| Source | Locations | Affected expression |
| --- | --- | --- |
| `silver_application_report_metadata.ads` | 44:51, 45:70 | `Has_Explicit_Output` parameter counts and ranges |
| `silver_application_units.ads` | 95:43, 100:53, 102:53 | `Pack` length and offset postconditions |
| `silver_application_units.adb` | 20:37, 22:37 | `Pack` offsets and used length |
| `silver_function_bindings.ads` | 65:38 | `Valid_Metadata` formal-count bound |
| `silver_procedure_bindings.ads` | 67:39 | `Valid_Metadata` formal-count bound |

Explicitly parenthesizing the existing GNAT left association is one source-level candidate. The application-units specification and body and both binding specifications feed the generated Lean source certificates. A candidate touching these files needs corresponding source checks for the exact new expressions. The remaining reassociation record, in `silver_function_bindings.spark` for its own specification, has a permitted origin. The single array-initialization record at `silver.adb:86:10` falls outside its compiler origin rule and belongs to the same `Lower_Name` loop as the two flow obligations.

## Next canonical native selections

Use the declaration lines from the candidate source with `python3 scripts/dev.py prove --subprogram FILE:LINE --task '#416'`. On the captured source the complete selections are as follows.

| Purpose | Selectors on captured source |
| --- | --- |
| Lowercasing, package scratch lifetimes and publish bounds | `silver.adb:74`, `silver.adb:271`, `silver.adb:314`, `silver.adb:440` |
| Caller contracts, warnings and path normalization | `silver.adb:114` and `silver.adb:21` |
| Changed arithmetic expressions, if selected | `silver_application_report_metadata.ads:39`, `silver_application_units.ads:89`, `silver_function_bindings.ads:46`, `silver_procedure_bindings.ads:47` |

The `Sibling_Prefix` declaration at `silver.adb:94` also needs a whole-helper selection if the repair changes that helper. If GNATprove expands a nested selection, use its containing unit and inspect coverage. Whole-driver and affected-unit results, including the raw warning origins, are needed before the next complete compiler audit. The completion and source-certificate checkpoints are separate work under the integration lead.
