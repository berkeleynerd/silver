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
