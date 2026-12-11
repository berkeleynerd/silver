# Body equality over the complete read effect

The original containing-unit run `20261204T154716-549810d370d8` reached the
`Lemma_Body_Equality` assertion of `Same_Read_Effect`. The Why3 branch
`def'vc.8` had zero valid attempts. Alt-Ergo and Z3 timed out, and CVC5
and its counterexample pass returned unknown. The original sampled Alt-Ergo
wrapper response reports an out-of-memory exception. The separate December 2
success used an earlier representation of body reads. The archive contains
the producer input, result state, sessions, sampled Alt-Ergo and Z3 queries,
and the original sources from both runs.
[Diagnostic and member hashes](diagnostic.json) · [Original solver evidence](originals.tar.gz)

The emitted goal requires logical equality of the two whole read-effect
records. Ada equality supplies equality of the watched-object flag, the
validity-query flag and the state-mask cells at all 585 positions. The
native repair exposes equality of the `Reads` components, then logical
equality of their nested `State_Reads` masks. The existing logical
read-effect comparison can use those facts on arbitrary body scans.
The sibling condition-equality helper uses the same proof steps.
[Source at the checked implementation](https://github.com/berkeleynerd/silver/blob/f583528426dbe91322c57d2d1561bfd5396831f5/src/silver_output_profile.adb#L5041) · [Independent native review](../../../reviews/review-native-body-read-equality-501.md)

Linux run `20261204T223313-cd9140f24188` selected the entire declaration at
`silver_output_profile.adb:5041` with the canonical level-two policy.
GNATprove and the focused policy audit discharged 1 flow and 8
proof checks for `Silver_Output_Profile.Lemma_Body_Equality`, including
both new assertions, the existing `Same_Read_Effect` assertion and the
original postcondition. Every retained Why3 root has a proved marker. The
run reserved 2 workers on CPUs 6, 7, with
a 16 MiB stack. The checked Output_Profile SHA-256 is
`115f4dfaabb9543594b7594e36d6a73dc210ad88e7a7a9d88de9a7fa06af8e8a`.
[Canonical policy, source records and member hashes](focus.json) · [Complete focused evidence](focus.tar.gz)

The repaired containing unit, complete native project and Lean source
checks are pending at this checkpoint. The native inventory contains 176 changed declaration or body
entries, including 73 in Output_Profile. Only this existing lemma's
content changed relative to the parser-equality repair.
