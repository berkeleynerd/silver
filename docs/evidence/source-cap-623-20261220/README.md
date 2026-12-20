# Source capacity experiments on Linux x86-64

[Decision and remaining obligations](../../research/source-cap.md) ·
[Silver #623](https://github.com/berkeleynerd/silver/issues/623) · 2026-12-20

The baseline is [23c14e91a9](https://github.com/berkeleynerd/silver/commit/23c14e91a90bd862233b40f2caa43c572b5be7b4)
after #661 and #672. [Baseline comparison](baseline.py) matched the
[recorded inputs](baseline.json) against the [prior complete evidence](../line-input-667-20261219/README.md).
The implementation at `ac4519e3a9` has identical product, proof, scripts,
catalogue, samples and tests. The original Linux run forced native analysis
with warm solver caches. The complete Lean build was cached and the axiom
audit fresh. There was no new full product run or independent kernel replay.
See [inventory](inventory/README.md) for the full input and dependency census,
[Lean](lean/README.md) for the isolated changes and
[solver workload](workload/README.md) for the growing application series.

## Original Silver programs

[The boundary test](boundary.py) appended spaces to the original
[greeting](../../../samples/greeting.adb) or to Main in the
[counter application](../../../samples/package_counter). At 4,096 bytes,
both passed check and compile. The copied files matched the originals,
the [report audit](../../../scripts/check_evidence.py) passed and the
executables returned the expected lines with empty stderr and status 0.

| Application | Main, spec, body in bytes | Units | Flow | Proof | Standard output before LF |
| --- | --- | ---: | ---: | ---: | --- |
| Greeting | 4,096 | 5 | 19 | 47 | `Hello, world!` |
| Counter | 3,573 + 176 + 347 | 6 | 20 | 48 | ` 9` |

With exactly one extra ASCII space in Main, both actions returned 2 for
both programs. No proof or build workspace appeared. All three counter
files still fit separately. [Results and source hashes](boundary.json)
bind the compiler to the [final affected suite](../line-input-667-20261219/regression.json).
These results locate the policy cutoff. They say nothing about tool
capacity beyond it.

## Procedure argument cost

[Issue #398](https://github.com/berkeleynerd/silver/issues/398) reported
about 9.5 seconds for a 3,915-byte Main with 20 writable actuals and
1,400 pairs of parentheses. [This reconstruction](admission/measure.py)
uses one input literal, independent initialized variables and one assignment
per output. The exact historical source was unavailable. Each source is
padded to 3,915 bytes. Named and positional calls have the same formal
order. Three passes ran forward, backward and then grouped by call style.
These are fresh `silver check` processes, including startup. There is no
proof or build in these timings. The trials shared a host with other work
on disjoint CPU masks. Small timing differences cannot rank the two styles.

| Writable actuals | 0 pairs | 700 pairs | 1,400 pairs |
| ---: | ---: | ---: | ---: |
| 1 | 134 / 125 | 124 / 141 | 130 / 128 |
| 10 | 131 / 128 | 167 / 150 | 157 / 178 |
| 20 | 138 / 137 | 201 / 193 | 231 / 267 |

Cells show median elapsed milliseconds, positional / named. All 54 valid
runs passed and six shallow alias controls returned 2. The
[raw times](admission/timings.json) include CPU seconds, per-process
peak RSS (272,992–275,608 KiB), exits and exact source hashes. At 20
outputs the deep named median used 264 ms of CPU. Startup and the shallow
call together took 135 ms of CPU. No attribution to an individual function
was measured. [Each writable actual](../../../src/silver_output_profile.adb#L8021-L8041)
can still cause a [new read of an input](../../../src/silver_output_profile.adb#L7947-L7961).
The increase is consistent with that path. Keep the #398 repair deferred.
Recheck representative deep calls before widening and preserve the
alias rejection if deriving a reusable read set. The old and current host,
compiler and input are insufficiently matched for a speedup claim.

## A bounded result across a call

These [#625](https://github.com/berkeleynerd/silver/issues/625) and
[#632](https://github.com/berkeleynerd/silver/issues/632) comparisons
are ordinary **Ada/SPARK**, using private functions and case statements
outside current Silver. [Originals](contracts/probe.py) and a
[saturating caller](contracts/frontier.py) use no contract annotations.
The project uses the same source directory for fresh proof and build.
The source bytes were checked before and after the commands. The
[archive](contracts/cases.json.xz) contains the original text and project,
run records, parsed SPARK reports, proof and build ALIs, Why orders and
sessions, and the observed solver input and process records. Absolute
argument paths are reduced to basenames. The archive omits executables
and retains SMT2 only for captured SMT2 calls. Costs below cover successful
applications. Negative controls have additional failed and counterexample
attempts. Their reports and diagnostics remain separate.

### What the caller can rely on

For each integer place i from 1 through 12 there is exactly one guard
`Place = i and then X in 0 .. 99-i`. Its result `X+i` lies in i .. 99
by addition on both endpoints. All other paths return zero. One Pick
covers all places, or four helpers each cover three consecutive places.
Show selects the unique corresponding helper, defaulting to zero outside
1 .. 12. This proves the same result for every pair of Integer inputs
within each comparison. All parameters are by-copy inputs of type
Integer. There are no library calls, writes, reads of shared state,
aliases, loops or recursion. Each return and each dispatcher path
assigns a result. Main supplies two Integer literals. No extra input
restriction is needed. This argument and the [source census](contracts/audit.py)
are specific to the exact templates.

In the first comparison the result subtype Points gives 0 .. 99, so
adding 1 lies in Display (1 .. 100). The tool emits no solver task for
Show. In the second, Display is 1 .. 99. Show returns 99 for 99,
otherwise it adds 1. This preserves the Integer overflow argument and
leaves one result range check. The actual caller formulas include the
result subtype constraint at every call and the branch premise.
With the same arithmetic but an Integer result and local, the body still
implies 0 .. 99. GNATprove leaves Show's upper overflow and lower range
checks open at line 65. No edited replacement, extra postcondition or
assumed summary was fed to the tools.

| Caller | Helpers | Source bytes | Peak helper / caller SMT bytes | Total SMT bytes | CVC5 units summed | GNATprove seconds | Sampled tree peak KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Add | 1 | 1,748 | 17,041 / 0 | 378,233 | 68,378 | 3.342 | 177,452 |
| Add | 4 | 2,196 | 2,526 / 0 | 82,804 | 27,272 | 4.162 | 166,688 |
| Saturate | 1 | 1,806 | 17,041 / 1,748 | 381,728 | 69,939 | 3.628 | 175,000 |
| Saturate | 4 | 2,254 | 2,526 / 5,749 | 94,301 | 30,921 | 4.522 | 168,796 |

The [results](contracts/results.json) separate maxima, sums, solver
wall time and Linux wait4 peak RSS by role. Steps are Why3 session values.
The [instrument](native/observe.py) forwards GNATprove's original
arguments to the pinned executables. Tree RSS samples at 20 ms can
miss peaks and double count shared pages. Timing includes observation
overhead. Every success built and ran with exit 0. Main has no observable
output. Execution is a smoke test. On this small workload, smaller
formulas cost more elapsed time. Compare the much larger [#601
measurements](../composition-601-20261218/README.md#measurements).

### Coverage and challenges

For both layouts the twelve additions require twelve overflow and twelve
result range sites. Each splits into lower and upper bounds, giving
48 successful CVC5 calls. Constant zero fits, the operands are Integer
already and all call arguments have their formal types. Show's extra
saturating check adds two solver calls. Its Why session also has one
or four Trivial leaves alongside these two, matching the call count.
These are recorded separately from dispatched tasks. Flow has one
termination check per function plus initialization of Value. Main
has no reported arithmetic or flow site. Its call appears in both ALIs
and its Effects claim depends on Show. Each successful Show safety claim
depends on safety and effects of every selected helper. The audit checks
the complete local SPARK entity set, claim edges, physical source sites,
Why labels, report splits, session results and dispatched filenames.
It trusts the producer for translation, static simplification and
correspondence of each formula to the reported check. An ALI, equal count
or successful process alone cannot establish that correspondence.

- Removing Show's range check at 68:20 from the saturating split report
  failed the site comparison. Replacing it with the helper check at 6:19
  identified both the missing and duplicated site with unchanged total.
- Changing only the first reward from 1 to 2 permits X = 98 to return
  100. The source audit computes that witness. The fresh native run
  failed at 6:19 and no safety claim for Pick_0 was supplied. Show's
  conditional claim still refers to it. This is why dependency closure
  matters even if a caller's own checks look good.
- Adding one space before the first helper changed the location of its
  termination check. The new source, reports, build and execution passed.
  The widened return mentioned above instead loses Show's safety claim.
  No failed proof was sent to the builder.

## Native cursor

The [standalone SPARK probes](contracts/frontier.py) contrast an
unconstrained String with a positive one-past index and a local
consumed count. With first = 1 and last = Positive'Last the former
requires 2,147,483,648. The tool reported overflow at 5:20 and exhausted
its step allowance. The arithmetic witness establishes the defect
independently of that exhaustion. Consume requires Used < S'Length
and returns the original next character with Used advanced by exactly
one and bounded by the chunk length. Its two flow and nine proof checks
passed, including runtime checks in its contract. This contract covers
arbitrary legal String lower bounds. It does not cover obtaining a
chunk, crossing chunk boundaries or computing a global offset.

## Reproduction

Run the following in this directory with Python 3.14, assertions
enabled. The adjacent inventory, Lean and workload notes give their
own replay commands. [The contract checker](contracts/audit.py)
recomputes the table and both report mutations without invoking the
compiler. [The timing checker](admission/measure.py) regenerates every
source and checks each digest and verdict.

```sh
scratch=$(mktemp -d)
python3 -B contracts/audit.py > "$scratch/results.json"
cmp contracts/results.json "$scratch/results.json"
python3 -B admission/measure.py
```

For fresh measurements use a configured Linux checkout with the
matching inputs, an existing Silver build and unused CPUs. Start in
this evidence directory. Use fresh destinations. Review the managed runs
and available resources first. The exact masks here are those used for
these runs. The application solver policy uses one worker, 100,000 steps,
timeout zero, memlimit 1,000 MiB and no inlining or loop unrolling.
The [exploratory options](contracts/probe.py) include saving tasks.
Each application uses a new object directory, with no proof cache.
The OS file cache was left intact. The measurement harness stops a
process group above 8 GiB sampled RSS, below 12 GiB free memory, below
4 GiB free disk or after 120 seconds. The call benchmark stops an
individual check at 60 seconds.

```sh
evidence=$PWD
cd "$(git rev-parse --show-toplevel)"
python3 -B scripts/dev.py runs status --task '#623'
silver=$(python3 -B scripts/dev.py paths | python3 -c 'import json,sys; print(json.load(sys.stdin)["executable"])')
out=$(mktemp -d)
ulimit -s 65536
taskset -c 6-7 python3 -B scripts/dev.py tool --task '#623' --jobs 2 \
  --workspace "$out/controls" --workspace "$PWD/.silver/linux-x86_64" \
  --input "$evidence/boundary.py" --input "$silver" --input samples/greeting.adb \
  --input samples/package_counter --input src --input tests -- \
  python3 -B "$evidence/boundary.py" "$PWD" "$out/controls"
taskset -c 7 python3 -B scripts/dev.py tool --task '#623' --jobs 1 \
  --workspace "$out/admission" --input "$evidence/admission/measure.py" --input "$silver" -- \
  python3 -B "$evidence/admission/measure.py" "$silver" "$out/admission"
for name in probe frontier
do
  taskset -c 6-7 python3 -B scripts/dev.py tool --task '#623' --jobs 2 \
    --workspace "$out/$name" --input "$evidence/contracts" --input "$evidence/native" -- \
    python3 -B "$evidence/contracts/$name.py" "$out/$name"
done
python3 -B "$evidence/contracts/archive.py" "$out" "$out/cases.json.xz"
python3 -B "$evidence/contracts/audit.py" "$out/cases.json.xz"
```

The workload admission checks used a separate build of the same source
(`afeb3dcbaaf8`) from the boundary and admission-cost runs (`98802ac94f8f`).
The two installs embed different workspace paths. No binary equivalence
claim is needed for the separate observations.

The original lead runs were `20261220T092152-fd92ac75cf9d` (boundary),
`20261220T092319-446ef398e0a7` (probe),
`20261220T092506-ff0234811471` (frontier) and
`20261220T093030-bc36c475a5fe` (admission). Each wrapper succeeded.
The negative proof outcomes inside them are intentional. The lead used
the Linux regression checkout at `ac4519e3a9`. To check the earlier full
evidence against the original archives, run `python3 -B baseline.py TREE
RUNS EXTRA` here with the source root, managed Linux runs directory
and directory containing the original `focused-review.json`. The
archived journals, tool installations and prior reports are required
for that additional check. The checked-in totals alone cannot repeat it.

## Review and scope

The independent review compared the [experiment commit](https://github.com/berkeleynerd/silver/commit/881b3dafc0e43d5178219589489bc4862982e2eb)
to the [baseline](baseline.json) and examined the draft result and
inventory incorporated in [the assessment commit](https://github.com/berkeleynerd/silver/commit/913b30ee5fb460c5c38fd349c29180d78adab10b).
The inventory input was the complete [environment export](inventory/environment.json)
with SHA-256 `86b3e39132b53fbb43732d51509d07ad882cb421a7f5373938d830ec10104317`.
The reviewer checked every retained witness edge against that export,
the declaration and proof ledgers, all 105 Lean module reuses, prior
receipts, both solver comparisons, the adverse controls and the
frontend evidence. No failure supplied a successful predecessor.
The reviewer found no blocker to reporting the research. The assessment
now separates space padding from the LF argument, an observed increase
from an impossibility proof, and the charged operators from uncharged
expressions. It identifies the overlap of the two theorem inventories.
This review did not rerun native or Lean proof.

| Work and selected setting | Scope and result | Time observed |
| --- | --- | --- |
| Lead, live model and effort unavailable | Baseline, boundary, #398, contracts, coverage and synthesis on CPUs 6–7. The call timing used CPU 7 alone. | Managed boundary 48 s, contracts 55 and 73 s, admission 22 s |
| GPT-6.3 Astra Max | Finite-source Lean prototype on CPUs 0–1. Resolved setup issues and checked the nine deltas. | Final managed run 111 s |
| GPT-6.3 Astra Max | Solver instrumentation on CPUs 2–4. Retained the guarded stop and checked the remaining controls separately. | Managed matrix 167 s and controls 73 s |
| GPT-6.3 Astra Extra High | Inventory on CPU 5. Reconciled earlier evidence and joined the graph after the observation guard. | Compiled export 566 s and continuation 192 s |
| Independent GPT-6.3 Astra Max | Read-only review on CPU 0 after the Lean run, including offline replay. | About 4 min 45 s |

Settings identify the assignments. Runtime model and reasoning effort
were not independently observable. Token and monetary costs were
unavailable. Managed durations include startup and contention. They
exclude preparation and other pilots and overlap across assignments.
The [Lean](lean/README.md), [workload](workload/README.md) and
[inventory](inventory/README.md) notes distinguish individual tool
times and unsuccessful probes. No additional complete product proof
was warranted for these isolated research files.
