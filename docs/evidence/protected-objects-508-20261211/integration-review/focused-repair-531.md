# Standalone reader coverage and solver cache validation

This record follows the [coverage finding](native-coverage-530.md) and
[cache diagnosis](cache-budget-531.md) for [PR #513](https://github.com/berkeleynerd/silver/pull/513).
The Linux x86-64 runs used a 65,536 KiB soft stack for the managed commands.
All durations below include managed setup unless identified as module times.

## Second full attempt on the shared cache

Run `20261213T154834-e00aeb9308d3` used eight workers on CPUs 0–7 and the
4,000 MiB compiler solver policy at [b3d18d380a](https://github.com/berkeleynerd/silver/tree/b3d18d380a).
It ended at 22:20 UTC on December 13 after 23,479.801 seconds. The managed
command exited 1 and the SARIF invocation reported 42. All 2,694 captured
inputs, 12 tools and 84 retained reports matched their recorded hashes or
original files. The 82 SPARK reports agreed with SARIF on all 23,307 check
rows and 6,822 diagnostics. The 2,320 flow and 20,986 successful proof
checks left exactly one unresolved postcondition. The 68 prior selections
matched within their recorded scope, including the reader's original
caller-only limitations.

Of 1,146 Why3 session files written during this run, only
`Read_Declarations` lacked a proved mark. The two attempt groups without a
valid result represent the same final equality and its counterexample
query. Individual attempts recorded 25 timeouts and 13 memory failures.
These counts include cached responses. No other obligation remained open.
This attempt and the first failed run remain failures. The
[separate focused result](compiler-budget-513.md) establishes a pass only
for the selected helper.

## Reader after the four contract edits

At [006bd7af11](https://github.com/berkeleynerd/silver/tree/006bd7af11),
build `20261213T222258-23c2cf07fa3e` passed in 21.802 seconds. The
[whole reader](../../../../src/silver_protected_report_evidence.adb)
selection `20261213T222329-b92a7a1e28a1` passed in 101.475 seconds on
CPUs 0–3. The build and proof matched on all 2,724 inputs and 12 tool
identities. The two tracked native changes since the 4,000 MiB declaration
focus were the reader body and the cache selector. The unit proof used the
focused workspace `focused/68de436393e706d3` and its own cache. Observed
CVC5 and Alt-Ergo processes had a 4,194,304,000-byte address space limit.

All 28 entities received full analysis. All 60 flow and 179 proof checks
passed. All 250 rows matched SARIF, including six loop notices, three
operator reassociation advisories, one array initialization advisory and
one numeric variant advisory. No caller-only notice remained. All 13
termination flow rows and the recursive variant check passed.

| Procedure | Full input domain | Checks under its own name |
| --- | --- | --- |
| `Reset` | Every word, including a full or overlong word | Global dependencies at line 40 |
| `Append` | Every word and character | Global dependencies at 46, increment range at 51 and array index at 52 |
| `End_Line` | Every parser state, including a failed state or an empty field | Global dependencies at 347 |
| `Scope_Event.Advance` | Every field number including its upper bound | Global dependencies at 520 and increment range at 522 |

Each procedure is finite and call-free, with no loop or recursion. The
tool generated no separate runtime check for `Reset` or `End_Line`.
None of the four declares `Always_Terminates`. Their bodies still accept
the original formal subtypes without preconditions. The terminal report
covers the callers `Read_Unit`, `Scope_Event` and `Model_Byte`, as well
as `Event`, `Read_Model` and `Assess`. The 38 earlier claims and all 203
premise occurrences match by predicate, source location and entity name.
Each new procedure has its own absence-of-runtime-error claim with an empty
premise list. The [focused receipt](reader-530.json) records the checks and
their owners. This selection replaces the protected reader entry in the
[historical index](focused-native-513.json).

## Lean source correspondence

The only Lean edits reproduce the four `Global => null` headers in
[ProtectedAli](../../../../proof/Silver/ProtectedAli.lean) and
[ProtectedWhySource](../../../../proof/Silver/ProtectedWhySource.lean).
The kernel still checks [the exact body equality](../../../../proof/Silver/ProtectedAssessmentSource.lean#L121-L122)
against the embedded Ada source. The first focused Lean attempt
`20261213T222258-f9379bf7c96a` failed in 90.243 seconds at the 8,192 MiB
process threshold on that equality. This repeated a recorded
[earlier limit](lean-memory-513.csv). The unchanged equality rebuilt in
63 seconds at 16,384 MiB.

The [focused retry](lean-observed-530.json) at the same revision,
`20261213T222640-08d2b38552c9`, took 141.241 seconds. Lean 4.34.1 used three
workers on CPUs 4–6 and three threads per process. The target
`Silver.ProtectedObserved` included both renderers and the body equality.
The fresh audit covered 2,263 modules and 231,829 declarations using only
`propext`, `Classical.choice` and `Quot.sound`.

Run [20261213T222942-92c70b1129fb](lean-complete-531.json) completed the
incremental whole-project build and fresh axiom audit on the same inputs
and allocation in 53.156 seconds. All 2,932 project modules were present.
The audit covered 280,676 declarations with the same three foundations.
The lead checked both tool hashes, 3,044 captured inputs, 2,934 workspace
files and 17,584 compiled artifacts against the managed receipts. The
four source differences from the previous complete Lean audit were the
two renderers, the corresponding Ada reader and the cache selection
script. The run reused Lake artifacts. Separate kernel replay was not run.

## Fresh declaration proof in the ordinary cache

The [retained check](declaration-531.json) in full run
`20261213T223647-e51b206cfa2b` shows that the generated declaration-reader
input matched the earlier full input byte for byte. The parent checksum
and all 194 split checksums agree with the focused proof. On December 14
at 01:45 UTC, every one of the 194 subgoals was marked proved, including
`def'vc.193`. The ordinary cache now separates the same solver keys by
policy. In the new directory, the Alt-Ergo key beginning `e7fc40b1` holds
a valid answer in 203.054 seconds and 2,091,198 steps. The old directory
retains the out-of-memory reply. The corresponding GNATwhy3 entry beginning
`0da250ff` gives a successful postcondition with check ID 1949, 203.076
seconds for Alt-Ergo, and signaled attempts for CVC5 and Z3. A signal
alone does not identify the reason an attempt stopped. No source, contract,
domain, parser or solver change was needed for this equality.
