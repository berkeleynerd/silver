# How Main exports its procedure table

The [#702 family](../../declaration-702-20261220/dependencies/README.md)
has three declaration steps in standalone Main. Only the middle step
changes the procedure table. Assume independent admission on the successful
path. Each scan uses one immutable original. Source token slots start at one.

## The successful path

1. The [direct form](../../../../src/silver_output_profile.adb#L142-L153)
   has 16 scanner steps. [Step](../../../../src/silver_output_profile.adb#L4467-L4484)
   consumes the context (slots 1–3), nine fixed tokens through slot 12,
   then calls `Read_Declarations`. The [loop](../../../../src/silver_output_profile.adb#L4325-L4359)
   tests for `begin` without consuming it. [Declaration_At](../../../../src/silver_output_profile.adb#L4272-L4291)
   selects the first successful alternative. [Small](../../../../src/silver_output_profile.adb#L3049-L3086)
   ends at slot 21 with empty procedure and formal tables.
2. The [header](../../../../src/silver_output_profile.adb#L9561-L9595)
   applies [Take_Token](../../../../src/silver_output_profile.adb#L466-L487)
   at slot 22, then [Skip_At and Name_After](../../../../src/silver_output_profile.adb#L386-L418)
   delimit slot 23. After slot 24 the [parameter step](../../../../src/silver_output_profile.adb#L9007-L9034)
   appends slot 25 as `Input_Output` and [closes](../../../../src/silver_output_profile.adb#L9068-L9090)
   on slot 30. The [pool theorem](../../../../proof/Silver/ProcedureHeaderValidity.lean#L120-L140)
   places the slice after the old pool. Main owns procedure 1, whose
   slice starts at formal 1 and has count 1. After checking the body
   and closing name,
   [installation](../../../../src/silver_output_profile.adb#L9525-L9546)
   appends the **header** span, slice and effects. The next cursor follows
   slot 51. [Value](../../../../src/silver_output_profile.adb#L3163-L3170)
   retains this table through slot 57.
3. [Read_Statements](../../../../src/silver_output_profile.adb#L9603-L9628)
   receives that table after `begin` at slot 58. [Expand_Body](../../../../src/silver_output_profile.adb#L4620-L4628)
   preserves it. [Completion](../../../../proof/Silver/ScalarInitializerSingleExecution.lean#L13-L23)
   requires a successful body, flow checks, the three footer tokens and
   trivia to EOF. [Completed.tables](../../../../proof/Silver/ScalarInitializerSingleCompile.lean#L43-L70)
   identifies both final tables with those at the start of Main’s body.

## What the current proofs connect

[CurrentSource.selected](../../../../proof/Silver/ScalarExpressionCurrentSourceEndpoints.lean#L38-L50)
requires physical worker execution, native contracts, public selector
contracts and acceptance. The [worker replay](../../../../proof/Silver/ScalarWorkerSinglePublic.lean#L14-L26)
uses the chosen header on the same source. With a physical library,
[single_results](../../../../proof/Silver/ScalarWorkerSingleEndpoint.lean#L12-L22)
also identifies the selectors on failures. In the model,
[admitted_execution](../../../../proof/Silver/ScalarInitializerSingleSourceAssurance.lean#L89-L101)
starts from `physicalResults`. [readEntry](../../../../proof/Silver/ScalarInitializerSingleRoute.lean#L118-L124)
recovers a successful declaration scan from a successful form.

The [selected reading](../../../../proof/Silver/ScalarInitializerSingleSelectedExecution.lean#L17-L32)
equates public procedures with `main.final.parser.procedures`.
Follow `main.declarations.path` through [direct](../../../../proof/Silver/ScalarInitializerMainDeclarationPath.lean#L13-L23)
to [ScannedDeclarations](../../../../proof/Silver/ScalarInitializerMainSourceExecution.lean#L50-L62).
Its [walk](../../../../proof/Silver/ScalarInitializerMainSequence.lean#L22-L31)
retains [procedure steps](../../../../proof/Silver/ScalarInitializerMainWalk.lean#L159-L181)
even though they emit no initializer row. [choose_source](../../../../proof/Silver/ScalarInitializerMainChoices.lean#L171-L181)
supplies declaration success. [successfulEnding](../../../../proof/Silver/ScalarCallProcedureObservations.lean#L124-L138)
then supplies exact [installation](../../../../proof/Silver/ScalarCallProcedureBodyNative.lean#L101-L109).
The [dispatcher](../../../../proof/Silver/ScalarInitializerMainSourceChecks.lean#L26-L31),
[parameter helpers](../../../../proof/Silver/ProcedureDeclarationHelperSourceChecks.lean#L16-L22)
and [procedure body](../../../../proof/Silver/ProcedureDeclarationHighSourceChecks.lean#L10-L12)
have current source checks.

## Failure and bounds

[Local_Procedures](../../../../src/silver_output_profile.adb#L9735-L9744)
tries the argument form only after direct failure. Two zero positions
give empty metadata by [selector evaluation](../../../../proof/Silver/ScalarInitializerSingleCompileSelectors.lean#L27-L41),
even after local installation. This family lacks `Silver_Arguments`,
so [acceptedContext](../../../../proof/Silver/ScalarInitializerSingleExecution.lean#L96-L116)
excludes successful fallback after a bad body or footer. [Form replay](../../../../proof/Silver/ScalarWorkerSingleFormReplay.lean#L169-L179)
includes failed declarations, statements and suffixes. Lean
[checks](../../../../proof/Silver/ScalarInitializerSingleCompileMetadataSourceChecks.lean#L16-L23) the
[ghost selector and public contract](../../../../proof/Silver/ScalarInitializerSingleCompileSelectors.lean#L60-L71).
Executable equality to [Procedure_Model](../../../../src/silver_output_profile.adb#L9665-L9670)
uses the [SPARK postcondition](../../../../src/silver_output_profile.ads#L73-L77).
The [source check](../../../../proof/Silver/ScalarInitializerSingleSyntax.lean#L40-L51)
for `Read_Form` likewise selects its contract.

The [driver buffer](../../../../src/silver.adb#L775-L804) uses [Silver_Profile](../../../../src/silver_profile.ads#L4).
[Read_Form](../../../../src/silver_output_profile.adb#L9697-L9722)
independently checks [1–4,096 bytes](../../../../src/silver_output_profile.ads#L16-L20)
before [copying the same bytes to a one-based string](../../../../src/silver_output_profile.adb#L155-L164).
[Work counting](../../../../src/silver_output_profile.adb#L2271-L2289) already
uses a [bounded cursor](../../../../src/silver_output_lexical.ads#L8)
before token traversal. [Lean](../../../../proof/Silver/ScalarWorkerSingleFormReplay.lean#L32-L40)
likewise gates traversal on [length](../../../../proof/Silver/Admission.lean#L103).
At capacity, position 4,097 represents EOF. The [native position bounds](../../../../proof/Silver/ProcedureBindingsNativeEquations.lean#L11-L22)
are separate from [storage for 141 procedures and 585 formals](../../../../src/silver_procedure_bindings.ads#L13-L22),
[identifier rules](../../../../language.md#L380-L391) and the
[work budget](../../../../language.md#L2050-L2056). Only `+` consumes one of the 63 operators.

## Initial diagnosis and follow-up

The first inspection identified the following route. Given the shifted [fixed token transitions](../../../../proof/Silver/ComposeAtomAdmission.lean#L148-L165),
specialize [context scanning](../../../../proof/Silver/Names.lean#L176-L209)
through `with Silver_IO;` and stop before `procedure`. The equality
[`Names.take = Compose.fixedAfter`](../../../../proof/Silver/ComposeSourceBridge.lean#L40-L48)
is [definitional](../../../../proof/Silver/ComposeSourceBridge.lean#L75-L80). Show
`Names.contextAfter` returns the end of slot 3 for direct and zero for
argument, using mismatches for `silver_arguments` at slot 2 and
`with` and `use` at slot 4. Then [readHeader](../../../../proof/Silver/ScalarInitializerSingleRoute.lean#L53-L69)
reaches the end of slot 12. Prove that dispatch selects Small before
using [subtype soundness](../../../../proof/Silver/ComposeSubtypeDeclarations.lean#L354-L393)
to identify the first step through slot 21. The [new Lean checks](../lean/README.md) now cover the header, Small
and procedure installation. See [the current result](../README.md) for
the remaining premises on the declaration walk. The token transitions and table projection use natural
positions. The native scan still requires the source bound.

## Verification

Source inspection at `58c6bc3fd7`. From the repository root run
`python3 -B docs/evidence/public-table-705-20261220/dependencies/references.py`.
The check verifies cited line ranges and compares `Output_Profile` line
contents to the existing Lean certificate leaves. It executes neither prover.

On Linux x86-64 on 2026-12-20 the check covered 61 ranges. All 400
body lines and 10 specification lines matched. A single CPU run took
0.074 seconds with 16,816 KiB peak RSS including the Python wrapper.
An in-memory extra space on body line 9,735 triggered a mismatch there.
