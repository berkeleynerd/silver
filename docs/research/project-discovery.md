# Why Silver cares about source size

**[Research #693](https://github.com/berkeleynerd/silver/issues/693) · Linux · 2026-12-20**

Use the same practical resource ceiling as ordinary SPARK where the
tools fail clearly for the same reason. **Silver stops much earlier
today.** Adding one space to an accepted 4,096-byte Main made Silver
reject it before generating a project. Direct SPARK proved, built and
ran those exact 4,097 bytes with both ordinary naming and Silver's
indexed project. In a 65,536-byte version, the same range check moved
to line 1,027. It still passed. All three direct runs discharged 19 flow
and 48 proof checks each. [Inputs, controls and replay](../evidence/project-discovery-693-20261220/README.md)
describe the differences in tool startup.

This experiment separates file length from program complexity. It added
whitespace to a guarded increment. It says little about adding rooms,
commands and state to the [adventure](../../roadmap.md#playable-multiplayer-mud).
At the *same* 4,096 bytes, [four guarded increments](main-capacity.md#two-kinds-of-growth)
required eight solver goals where one needed two. Control flow and
[how calls compose](source-cap.md#dense-source) matter independently.

## What would break if we removed the check today?

Silver uses the aggregate byte count to justify storage and proofs. For
example, its [procedure matcher](../../src/silver_library_reports.adb#L1595-L1609)
requires the **entire source** to be at most 4,096 bytes before it can
associate a proof report with `Main.Update`. So does its
[specification for raw reports](../../src/silver_library_reports.adb#L4078-L4084).
Enlarging the input buffer alone would leave Silver unable to make that
match even for the 4,097-byte control. This follows from the code.
The current driver rejects the source earlier.

The [other dependencies](../evidence/project-discovery-693-20261220/scope/README.md)
include source positions, declaration storage, report capacity and Lean
membership. The [Oracle](../../oracle.md) requires automatic proof of all
required checks on the same source that is compiled, across all admitted
programs. Ordinary SPARK users can encounter an unproved check and revise
their code or annotations. Silver promises to discharge those checks
without asking an author for annotations. It must decide membership
independently of whether a prover happens to succeed.

## Where to stop

| Observation | Consequence |
| --- | --- |
| Both paths demonstrably exhaust host resources and stop | Record the input, configuration, cause and failure. Withhold the executable. The [existing infrastructure assumptions](../assurance.md#L1746-L1768) allow us to end that investigation there. An unexplained exit, timeout or resource guard alone cannot establish the cause. No exhaustion occurred here. |
| A tool runs out of representable positions | Account for that dependency when defining the supported range. In [two earlier direct SPARK trials](../evidence/segmented-positions-20261220/paired/README.md#a-reproducible-stop-before-proof) the project reader failed converting the length of a 2 GiB null Main before translation. Extra RAM cannot widen that integer. The first failing size remains unknown. |
| A tool continues with changed inputs or incomplete evidence | Check selection, source identity and obligation coverage even after success. In [two long-path builds](main-capacity.md#where-the-argument-stops) the binder lost part of a mapping path and continued with a warning. The observed executables still matched. [#694](https://github.com/berkeleynerd/silver/issues/694) tracks the remaining risk. |
| A valid Silver program fails automatic proof with sufficient resources | Treat this as a defect. Preserve the required checks and block publication. A failure of one solver can be recovered by the configured portfolio. |

## What fresh discovery established

For the small indexed Main, the [GNATprove parent](../evidence/project-discovery-693-20261220/kb/README.md)
checks its metadata and skips parsing its text at this stage. We identified
all 71 entries of its embedded configuration database. In three fresh
builds the [selected lookups](../evidence/project-discovery-693-20261220/README.md#what-the-processes-looked-up)
agreed after accounting for changing paths and process IDs. Adding one
byte to the temporary directory moved the translation child's calculated
Main start by 4,096, exactly as predicted. The native build still had the
largest starting offset.

The first unsupported step is predicting which compiler, runtime and
configuration a fresh process will select from installation hashes and
path lengths alone. Search order, directory entries, failed probes and
tool responses matter. The observed templates give a conditional bound.
They leave the selection branches and their simultaneous storage open.
This limits what [#91](https://github.com/berkeleynerd/silver/issues/91)
can infer before launch. It gives no reason to choose another source cap.
A narrower supported search environment would need a separate decision.

## Recommended next step

Focus on a restriction Silver imposes even when SPARK succeeds. Under
[#89](https://github.com/berkeleynerd/silver/issues/89) and
[#90](https://github.com/berkeleynerd/silver/issues/90), try matching
`Main.Update` to these real reports using checked spans into the full
original. Test both sides of 4,096, long padding, changed names, shifted
locations and missing checks. Prove agreement between the executable
comparison and its model or identify the first remaining dependence on
total size. This would test a reusable replacement for a real blocker.

Keep reliable failure handling in [#88](https://github.com/berkeleynerd/silver/issues/88).
Return to vendor discovery for a concrete representation or input
selection risk, or when the production launch design is known. An
inventory of every possible host allocation failure would do little
to remove the immediate Silver restriction. The [current 4,096-byte rule](../../language.md#L142-L150),
value limits, toolchain and Oracle stand. This study changes no admission
rule and leaves #119 deferred.
