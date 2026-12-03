# Final scalar proof review and response

Claude Fable 5.2 at Max reviewed frozen `d8e5161c27` using Read, Glob and
Grep only, from 01:40:46 to 02:09:13 UTC on December 3. The launcher verified
the applied settings; the retained terminal metadata reports the observed
model, elapsed time and usage. The unchanged [report](report.md) and
[prompt](prompt.md) preserve its scope and explicit limits. No proof or test
ran in the review worktree. This is a scoped implementation review, not the
final validation or merge verdict.

| Finding | Response and validation status |
| --- | --- |
| N1, missing declaration-dispatch gate | Accepted. `94d0b63f9f`, integrated in `8e15ede0a7`, imports the actual Main dispatch source check into `WorkerSource.Sources`. The helper batch `20261203T022911-59747774204d` passed with 190,982 audited declarations. The public caller and complete audit remain pending. |
| N2, overbroad correspondence description | Accepted. `080e643492`, integrated in `87d3b19d4e`, names the predicate/scanner scope precisely. The packed endpoint additionally carries the current package `Actual.CheckedSource`; `b5ca92eb4f` places the current Main gate there rather than in the older model's shared interface. Package caller validation remains pending. |
| N3, non-literal denotation for unused reads | No repair requested. Retain the documented native-contract argument and reached-state proof identified by the reviewer. |
| N4, no separate package header/global site in `PhysicalReads` | Retain the complete-result scanner equality used by the package path. This is a scope note, not a missing result identified by the review. |
| N5, stale unfinished wording | Keep complete-validation status pending. Update the final delivery wording after its actual checkpoint; do not promote support from the scoped review. |

Separately, the combined Lean attempt exposed obsolete package literal pins and
a local initializer proof still matching the former grammar constructors.
The repairs bind the current typed package trees to the actual Ada and label
the retained older pipeline as conditional model semantics. They do not weaken
source equality, alter native code or supply an old model as the current
implementation. The [independent Astra Max delta review](../review-scalar-source-repair-20261203.md)
found no consequential proof defect at `b5ca92eb4f` plus audit delta
`82fd144d1a`. It independently traced all 2,516 retained modules, confirmed N1/N2
and the current/model separation, and requested one historical-scope correction
in docs/assurance.md. The final documentation preparation includes that correction.
Focused package and complete kernel validation are still pending.

The reviewer did not re-execute any assurance checkpoint and disclosed several
untraced details. Its findings do not establish complete native/Lean/regression
coverage. The separate evidence packet retains those results and limitations.

## December 3 final disposition

All six package/public callers and the complete 2,516-module audit passed
on the source carrying the N1 dispatch gate and the N2 current package
correspondence. The delivery wording requested by N5 now identifies the
current physical endpoint and the historical conditional model. Independent
closing review verified the final wording against the proof source. N3 and
N4 retain their reviewed native-contract and scanner-result arguments.
[Closing review](../review-scalar-closing-source-evidence-20261203.md)
[Complete assurance and regression evidence](../../scalar-expression-calls.md#delivery-assurance-and-validation)
