# Parser state equality over procedure effects

Two goal branches were unresolved in the original Why3 sessions written by
Linux run `20261204T154716-549810d370d8`. The containing
`Silver_Output_Profile` run was still active when these sessions were
captured. Its complete native result requires a terminal report.
[Source, attempt and archive manifest](diagnostic.json) · [Original inputs and sessions](originals.tar.gz)

| Full-contract owner | Branch | Alt-Ergo | CVC5 | Z3 | CVC5 counterexample |
| --- | --- | --- | --- | --- | --- |
| `Same_Parser_Procedure_Items`, line 3287 | `def'vc.1` | Timeout | Unknown | Out of memory | Unknown |
| `Lemma_Parser_State_Same`, line 3352 | `def'vc.24` | Timeout | Unknown | Timeout | Unknown |

Why3 recorded a 60-second, 1,000 MB allowance per prover and a separate
10-second counterexample attempt. The original cache responses for the two
sampled Alt-Ergo queries both report an out-of-memory exception. Z3's
sampled response for the first branch also reports an out-of-memory error.
The manifest gives the exact query and response hashes and write times.
The archive includes all four sampled Alt-Ergo and Z3 inputs. The Why3 XML
retains the CVC5 and counterexample statuses.

The helper and lemma have exactly the same Ada source bytes as the prior
successful complete run `20261202T150232-bff294c5404c`. In that run CVC5
and Z3 proved the first branch, and all three provers proved the second.
The current `Procedures.Signature` adds an `Effect_Summary` to its four
scalar fields. Two fields of that summary are packed five-element
`Names.Operation_Set` arrays. [Procedure metadata](../../../../src/silver_procedure_bindings.ads) · [Operation set](../../../../src/silver_names.ads)

In the first sampled Z3 query, Ada equality of two signatures compares
the direct and transitive effect bits at indices 0 through 4. The goal
requires equality of the bounded signature arrays at indices 1 through
141. The emitted query gives the outer arrays an extensionality axiom.
It gives the inner maps a getter and a definition of Ada array equality.
There is no axiom in that query connecting agreement of the five inner
getters to equality of the inner map representations. In the caller query,
the remaining goal is the same outer equality for `Left.Procedures.Items`
and `Right.Procedures.Items`.

The next focused check should expose checked equality of both operation
sets inside each signature comparison. The existing
`Same_Parser_Subtype_Visibility` ghost helper accepts exactly
`Names.Operation_Set` and has the checked `Logical_Equal` contract.
The complete array helper and caller contracts, their incorporating
parser-state operations and the containing unit require verification
on the repaired sources. [Output profile](../../../../src/silver_output_profile.adb)

## Checked repair

The repaired array helper keeps per-index Ada signature equality and adds
the checked logical equality of the direct and transitive operation sets.
The reverse parser-state lemma shows that both bits agree for every
procedure index and every operation, then establishes both inner logical
equalities before using the outer equality. Both changes are static ghost
proofs. [Implementation](https://github.com/berkeleynerd/silver/commit/247eff19b21542dbdc158b4aab2708a8488899db)

| Full-contract owner | Canonical selector | Flow | Proof | Duration |
| --- | --- | ---: | ---: | ---: |
| `Same_Parser_Procedure_Items` | `20261204T204758-b6f86e5081ab`, line 3287 | 2 | 1 | 44.932 s |
| `Lemma_Parser_State_Same` | `20261204T205001-2a5b183dd9b5`, line 3357 | 1 | 39 | 54.898 s |

Both Linux x86-64 runs used the canonical full-contract policy, two
workers on CPUs 6 and 7, and the 16 MiB stack. The retained raw reports
give each requested owner SPARK status `all` and empty `skip_proof`,
`skip_flow_proof` and `pragma_assume` arrays. The current checker reproduced both complete selector
counts. Each Why3 session has a proved root. The source hash is
`f5710848a4865476917a70941efe3f808ef7c99c45d345b20ca83edebde10540`.
The verified archive contains the original reports, journals, source,
inputs and sessions for both selectors. Source correspondence and the
complete native, executable and regression checks on the final inputs
are separate delivery work. [Run and member hashes](repair-focus.json) · [Original focused evidence](repair-focus.tar.gz)

The independent reviewer checked the inner equality argument, the caller
assertions, the immutable Ada source, both managed journals and all Why3
root and split-goal markers. It identified the outer state comparison, the
opposite state implication and the array-parameter caller for final coverage.
[Independent review](../../../reviews/review-parser-procedure-equality-c810515d87.md)

### Parser-state callers

The three complete caller contracts passed on the same repaired Ada source, with two Linux workers on CPUs 6 and 7 and the 16 MiB stack. The checker reproduced the selected owner and counts for each run. The raw reports have full SPARK coverage, empty skip and assumption lists, and a proved marker on every retained Why3 goal.

| Owner | Declaration | Managed run | Flow | Proof |
| --- | ---: | --- | ---: | ---: |
| `Same_Parser_State` | 3304 | `20261204T205704-e2ab57e70f83` | 2 | 1 |
| `Lemma_Parser_State_Equality` | 3346 | `20261204T205752-300aab2b86f5` | 1 | 1 |
| `Append_Array_Parameter` | 8723 | `20261204T210654-60a8dffc75b7` | 2 | 9 |

The earlier `Append_Array_Parameter` run `20261204T205845-7030c4b12159` selected the body at line 8731. GNATprove discharged its 11 checks and identified the owner at declaration line 8723. The managed checker rejected the mismatched selector. The packet retains that attempt and the successful declaration rerun. The containing-unit result and complete compiler audit remain outstanding. [Run and member hashes](caller-focus.json) · [Original caller reports, inputs and sessions](caller-focus.tar.gz)
