# Gemini review of PR #466: response

## Target, provenance and current status

The owner supplied Gemini's formal review of PR #466 at `c266f90cd0`, compared
with main `91bc7c0074`; the governed native/proof snapshot was `d5ad252c38`.
The report identifies Gemini 4 Carbon / High and three read-only research
subthreads at the same settings. It reports about 37 minutes elapsed, including
about 2.7 minutes of isolated native tool probes, on Linux x86_64 CPUs 0–7.
Runtime token/cost telemetry and the isolated probe artifacts were not supplied.
Those timings and probe outcomes are reviewer-reported, not reproduced here.
This document summarizes and dispositions the owner-supplied report; it is not
a verbatim transcript or a new independent external review.

The owner approved the repair plan on December 3. The response is **in progress**
on PR #466. The earlier successful native, Lean and regression records retain
their actual inputs and outcomes; they did not establish the missing F1
sequential-output correspondence. The prior closing verdict is superseded for
merge readiness. No feature merge is authorized by this repair instruction.

Tracking: [F1 #472](https://github.com/berkeleynerd/silver/issues/472),
[F2 #473](https://github.com/berkeleynerd/silver/issues/473) and
[F3 #474](https://github.com/berkeleynerd/silver/issues/474) are in milestone 29.
The regression additions belong to #465. The separate
[portfolio follow-up #475](https://github.com/berkeleynerd/silver/issues/475)
is Backlog under #373 and creates no additional feature merge gate.

## Findings and disposition

| Finding | Assessment and required action | Status |
| --- | --- | --- |
| F1, Medium: call-bearing procedure output prefixes omit sequential/frozen equivalence | Confirmed on both Main-local and package routes. Add ordered execution of the original assignments, derive equivalence to frozen evaluation and installation from source/layout facts, and consume it in the source-assurance chain for every fitting invocation. No new ToolContract premise or weaker assurance claim. | Required before merge; proof repair in progress. |
| F2, Medium: expression-function completion contradiction | Confirmed. Reconcile the current language status and the stale unfinished-assurance sentence. Distinguish the prior successful checkpoint from the pending F1 correction, then record the repaired checkpoint when available. | Documentation repair in progress. |
| F3, Medium: operator-reassociation warning policy contradiction | Confirmed. Document the exact allowed advisory in Main and the selected package body, preserving rejection in package specifications and every origin/provenance/severity/suppression requirement. | Documentation repair in progress. |
| Stale current delivery wording and subscript BNF | Correct current status/prefaces while preserving dated history. Describe recursive exclusion of Integer and Boolean component reads consistently with the existing prose and recognizer. | Documentation repair in progress. |
| Five persistent regression gaps | Add focused signed-minimum and Boolean-component admission controls plus three full compile fixtures: package operators/unused expression function; bare named-array actuals/unused local expression function; wide-result slice comparisons. | Tests in progress. |
| Single endpoint omits already-proved source gates from its statement | Retain the existing checked gates in the exposed single-file endpoint. These are already audited closed theorems; this is a theorem-interface improvement distinct from F1. | Included with proof repair. |
| PhysicalSource execution/native-contract premise inhabitation | The premises remain explicit and disclosed. The reviewer found no remaining subtype-domain contradiction. A broader construction of witnesses is deferred; this response adds no premise and does not describe an unconstructed witness as established. | Dispositioned; no separate modeling project in this repair. |
| Self-nested expression-function solver portfolio margin | Reviewer reports costly CVC5/Z3 behavior and successful Alt-Ergo discharge through nesting 22. Retain the bounded performance question under #373. This is not a demonstrated complete-portfolio failure or authorization to alter application solver policy. | Performance follow-up; no experiment or policy change in this repair. |

The report also found no concrete admitted-program runtime/admission failure,
reported complete static module/import and token coverage, and checked the
previous subtype-domain repairs. Those findings do not substitute for F1's
missing operational equivalence or for validation of the repaired proof inputs.

## Proof repair and acceptance

The prior `ProcedurePrefixAt.sequential_eq_frozen` covers the older call-free
actual language. The current `OutputPrefix.evaluate` reads each row against a
fixed state; `LocalProcedure.run` and package `Initialization.enter` then install
the resulting vector. Preserving row order alone does not prove equivalence
with Ada's immediately executed assignments.

The repair must cover empty prefixes, mixed/interleaved formal modes, Integer
and Boolean outputs, unused routines and all admitted call nesting. Main-local
read preservation includes named scalar/Boolean slots, Integer-array descriptor
cells, whole-array forwarding and component/subscript reads. Package preservation
uses the reached fixed layout and unchanged captured globals, including
transitive private-state reads. Independence must follow from admitted source
and layout facts. An unused equality theorem or a caller-supplied agreement
premise does not close F1.

Focus-check new full-domain helpers before their local/package callers and the
public source endpoints. Independently review that both source-assurance routes
consume the equality. Then run the complete incremental Lean/source/module/axiom
checkpoint and affected regressions, with independent reconciliation of the
final inventory. Reuse the native compiler audit only after checking unchanged
governed native/tool inputs. The new compile fixtures still exercise application
GNATprove, report auditing, build and execution. Preserve warm caches and failed
runs; no cold rebuild or kernel replay is added.

## Assessment and implementation rounds

| Round | Selected model/effort | Result and limits |
| --- | --- | --- |
| Independent F1 assessment | GPT-6 Astra / Max | Static inspection confirmed both missing sequential links and identified a prefix-specific/local-layout repair. No governed edit or proof run in the assessment. |
| Regression-gap assessment | GPT-6.1 Sol / Extra High | Static inspection accepted all five targeted gaps, identified adjacent producer/test coverage and consolidated additions into three native fixtures plus admission controls. No validation run in the assessment. |
| F1 implementation | GPT-6 Astra / Max | In progress. |
| Regression implementation | GPT-6.1 Sol / Extra High | In progress in an isolated worktree. |
| Documentation implementation | GPT-6.1 Sol / High | In progress in an isolated worktree. |

Model/effort entries identify selected settings. Independent runtime model,
token/cost and elapsed-time telemetry for these Codex subthreads is unavailable.
The lead coordinates integration and review. All validation shares the host's
eight-CPU allocation; guest affinity is 0–7 and the host reports eight CPUs and
64 GB nominal RAM. Worca remains stopped.
