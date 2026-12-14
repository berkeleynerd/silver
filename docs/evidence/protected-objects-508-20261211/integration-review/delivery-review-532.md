# Renewed Linux delivery review for protected scalar objects

The independent reviewers examined [the candidate at
`caf74b7e72`](https://github.com/berkeleynerd/silver/tree/caf74b7e72386d1adc5792ab69c2880b66aa83e8)
against [main at
`c83ebc8f48`](https://github.com/berkeleynerd/silver/tree/c83ebc8f4890e0aae09a732b9d670c5abdad0ac5)
on December 14, 2026. The earlier review targeted `e6743ccba0`.
The [disposition table](../../../protected-objects.md#response-to-the-december-14-review)
accounts for all 26 findings. The implementation through `8ad2d8bbf8`
includes the replacement receipt derivation. The subsequent two commits
clarify assurance and record validation.

## Terminal Linux results

[Full suite `20261214T153915-26ec0cdaab6e`](applicability-532.json)
passed all 1,015 methods at `397e1cf5ee` on December 14. The managed run
lasted 9,906.657 seconds, of which unittest reported 9,895.417 seconds.
It finished at 18:24:31 UTC. The two manifest methods covered 97 ordinary
and three protected applications. The dedicated Singleton test and the
64-leaf dynamic expression passed. No method failed or was skipped.

The [final assignment](applicability-532.json) credits 982 of those passes
and replaces the other 33 with the corresponding passes on the integrated
Lean tree in run `20261214T160624-bb11645d521c`. This covers 1,015 distinct
methods once each. No result from the earlier 984-method inventory is needed.
Both managed runs, test phases and wrappers exited successfully.

## Regression applicability

The regression reviewer independently reconstructed the inventories at
`397e1cf5ee`, `8418b68bba` and `caf74b7e72`. All three have 70 test modules,
97 classes, 972 direct test methods and 43 inherited methods. The 31 new
methods since the first 984 comprise 15 protected report cases in both
the Python and native suites and one protected declaration test.

Between the full regression checkout and the implementation, 30 Lean
modules were added and 13 changed. The compiler, scripts, catalogue, sample
files and tests agree. All 33 methods in the two modules that scan the
Lean tree have [fresh results at `8418b68bba`](lean-tree-tests-532.json).
This selection covers the two source scans, all 12 platform isolation
fixture setups and the subprocess under a symlinked temporary directory.
Four other import traversals reached 924, 964, 48 and 584 files in each
tree. None reached a changed module. The other Lean tests read unchanged
generators, selected bindings and audit roots or create synthetic projects.

The reviewer checked the 502 additional tutorial and report fixture files
in each validator, including all 304 protected blobs referenced by 19 cases.
The manifest tests require the language file and a nonempty fragment
identifier. They do not read the changed language rules. The sample and
Rosetta trees match the [Singleton assessment](../../../../rosetta/assessment-protected-objects-20261211.md)
at `6cd09582da`. Only Singleton advances to Stage 1, at rank 90. The
package owns a single initialized private Integer. Direct and wrapped calls
observe the same object.

Both Linux x86-64 test processes had one worker and a 65,536 KiB soft
stack. CPU 4 ran the full suite and CPU 6 the affected selection. Each
used a private mount for temporary test storage. The wrappers verified
fixture Git discovery after dropping privileges. The reviewer rehashed
3,293 and 3,323 prepared inputs respectively, 2,726 inputs for each
compiler build and all 12 selected tools. In each pair the test and build
agree on 162 shared inputs. The build inputs differ only in installation
paths and the Alire update timestamp. Each checkout used its own compiler
and image adapter. The compiler and adapter hashes from each checkout
agreed before and after its own test run.

The reviewer found that the first local result counter could miss a test
whose description appeared on a separate line along with the preceding
pass. The corrected counter checks all four such descriptions against
the source and verifies each full identifier once. This affected only
the extraction of progress from the logs.

## Integration and proof

The delivery reviewer traced `ProtectedCurrentSourceSafety.packed_safety`
through `Observed` and `Emitted.decode`. Both [evaluated reader results](receipt-review-532.md)
belong to the same issued packet. The source-indexed assessment supplies
the ceiling used at the guarded Main report read. A failed ALI parse
establishes rejection even when the native arrays contain partial writes.
The ordinary route bypasses this assessment.

The [external assumptions](../../../trusted-boundary.md#library-level-protected-object-boundary)
still cover faithful producer output, the execution environment and runtime
behavior. The proof also depends on the physical worker premises and human
review of primitive interpretations. It establishes no unconditional
success of the raw report reader or publication effects. The reviewer
found no change to the admitted domain, Oracle or required obligations.

The reviewer compared all three [Lean receipt hashes](lean-complete-532.json)
and 3,076 inputs with the delivery tree. The project, log and receipt agree
on 2,964 modules and 283,047 declarations. The incremental build had a fresh
audit allowing only `propext`, `Classical.choice` and `Quot.sound`. It did
not include a clean rebuild or separate kernel replay. The reviewer matched
the five [compiler receipt hashes](native-full-532.json), 156 tracked
inputs and 86 archive hashes including 84 raw reports, and recounted 2,324
flow and 20,980 proof checks in 82 units. The [independent native review](native-full-532.md#independent-terminal-review)
addresses cache separation and reuse, SARIF reconciliation, claims and
solver sessions. The [controls review](controls-review-532.md) addresses
rejection cases, naming and UTF-8 roots.

## Review scope and timing

The first parts of both reviews were read-only and conditional on the
terminal suite. The regression reviewer used CPU 2 for about four minutes
through 16:24:40 UTC. The delivery reviewer used CPU 3 for at least 194
seconds from 16:21:06 through 16:24:20 UTC. Both used GPT-6.3 Astra
according to the session archive. The selections were Extra High for
regression and Max for delivery. Neither reviewer could confirm live
effort or measure CPU time. Neither launched tests, builds or proofs.
The [round record](validation-cost-513.md#receipt-review-and-repairs-under-532)
separates tool execution from review time.

### Terminal regression decision

**Accepted for Linux regression and sample coverage, including #515.**
The same independent reviewer reconstructed the full headers from test
source, checked the commands, phases, final events, logs and wrappers and
verified both executable pairs. Each of the 1,015 methods has exactly one
applicable passing result. This includes all 12 Rosetta methods, both
manifest tests and the dedicated Singleton test. The reviewed assignment
file has SHA-256
`381dcd2f804d902b1bdaa133dfbb26cc96ede061b8aabe63886bf668976be254`.

The read-only terminal review on CPU 2 took at least 74 seconds from
19:00:20 through 19:01:34 UTC. The assignment retained GPT-6.3 Astra
Extra High. Exact live settings, tokens and cost for this follow-up
were unavailable to the reviewer. No additional validation ran.

### Independent delivery decision

**Accepted for publication and renewed merge readiness.** The independent
delivery reviewer examined
[`81ed002d96`](https://github.com/berkeleynerd/silver/tree/81ed002d96c52bd37824a190fd6d38d608c6d70a)
against `c83ebc8f48`. The six files added or changed since `caf74b7e72`
contain documentation and evidence. Both complete audits still apply.

The reviewer verified the assignment hash above, the build and test
journals and logs, both wrapper hashes, both terminal successes and the
982 plus 33 assignments. The reviewer accepted the independent regression
and Singleton decisions and reproduced the 83-run cost accounting,
including the 40 failed iterations. The receipt and driver claims retain
the documented limits. No required correction remains for the one-object,
single-caller scope of #417. The owner decides the merge. Keep #417 open
until the verified delivery reaches main. Native macOS validation remains
independent.

The read-only terminal review on CPU 3 took at least 65 seconds from
19:02:13 through 19:03:18 UTC on December 14. GPT-6.3 Astra Max was
selected. Exact live variant, effort, token count, CPU time and cost for
the follow-up were unavailable to the reviewer. The reviewer made no
edits and launched no builds, proofs or tests.

## Independent review of the response to #543

**Accepted for renewed merge readiness on December 14, 2026.** The
[second review](https://github.com/berkeleynerd/silver/issues/543) examined
`e6743ccba0`, before the receipt repairs. The independent reviewer checked
the [response from `00f9b2357b` to `fd552a5075`](https://github.com/berkeleynerd/silver/compare/00f9b2357bde14305c53bf5f6676b7dce333eade...fd552a5075a261883acaca03435d27520106f121)
including the owner record on main at `c95902674d`. The reviewer also
checked both corrected files before commit. The lead matched their Git
blobs to [`df2b51f87b`](https://github.com/berkeleynerd/silver/commit/df2b51f87bae849ea13a4e2db5babdeefe16d19e).
The sole correction limits the proposed example in #542 to the worker
equations and contracts. Producer fidelity and workspace stability
remain external premises.

The [seven dispositions](../../../protected-objects.md#response-to-review-543)
preserve the single-caller scope. The reviewer accepted the reader and
report claims, the #418 prerequisite, the deferred #545 contracts and
the limits on solver and stack observations. The seven changed files
through `df2b51f87b` are Markdown. The four JSON records for #532 match
`81ed002d96` byte for byte. The complete Linux audits and 982 plus 33
test assignments above still apply to the implementation at `8ad2d8bbf8`.
No build, proof or test rerun was needed. The owner decides the merge.

| Read-only work | Selected settings | Outcome |
| --- | --- | --- |
| Receipt and getter assessments | GPT-6.3 Astra Max, two reviewers | Distinguished #532 repairs from the earlier review and identified the separate concurrency requirement. |
| Solver assessment | GPT-6.3 Astra Extra High | Confirmed shared slots and negative replies. The cause of any timeout across worker counts remains unestablished. |
| Input inventory | GPT-6.2 Sol Extra High | Checked selectors and the archived records against the accepted candidate. |
| Independent response review | GPT-6.3 Astra Max | Accepted after the correction above. Linux x86-64, CPU 1, 22:19:06–22:20:51 UTC, at least 105 seconds. |

These are assignment settings. The final reviewer identified the GPT-6
family. Exact live variants and efforts, other precise elapsed times,
CPU time, tokens and cost were unavailable. The lead integrated the
findings and checked links, input identity and the correction.
