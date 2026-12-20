# What reaches a solver for one guarded increment?

**Linux · 2026-12-20 · [#623](https://github.com/berkeleynerd/silver/issues/623)**

A fixed expression and fixed operand ranges do **not** bound the surrounding
solver context. In [these applications](cases.py), one extra call already
changes a 585-byte task to 892 bytes. At 32 private cells, CVC5 exhausted
its step allowance on the lower bound. Z3 discharged it. This happened
on a 3,319-byte input accepted by `silver check`. A proof of the two
endpoint inequalities needs very little information. The current producer
can send much more.

## One site, several ways to grow

Every source has Main, a package specification and its body. Main passes
1 to `Update (X : in out Small)`. Every routine is checked over the full
`Small` range 0 .. 9. Track the assignment in
`if X < 9 then X := (X + 1); end if;` throughout.

* **Unused** adds independent public procedures, each with the same check.
* **Fan** assigns X successively from N ordinary identity functions.
* **Block** and **Expr** call just the last function in a chain of N
  identities. Each body returns the preceding call, with a block or an
  expression body respectively. All three function families preserve X.
* **Branch** uses N successive equality tests and replaces the matching
  digit with its successor modulo ten, written as a literal.
* **State** takes the larger of X and each successive package cell, then
  stores X in that cell. State enters with the full declared range.
  These are sequential accesses to package state.

Selected fresh whole-project measurements follow. **SMT** is the largest
completed input to any solver in bytes. **Steps** is the largest raw
CVC5 resource count, including failed attempts. **RSS** is the largest
solver process peak in MiB. **Seconds** covers the whole instrumented
GNATprove invocation. Each row is one observation. Time includes startup
and the observers. The [full table](summary.csv) separates runtime, total
and maximum task size, application-wide storage, memory and step counts.

| Family | Source bytes | Range sites | Dispatches | SMT | Steps | RSS | Seconds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Base | 411 | 1 | 2 | 585 | 275 | 22.8 | 1.13 |
| Unused 8 | 1,619 | 9 | 18 | 586 | 275 | 22.9 | 4.22 |
| Unused 64 | 10,240 | 65 | 130 | 586 | 275 | 22.9 | 28.37 |
| Fan 8 | 1,571 | 1 | 2 | 5,960 | 1,926 | 23.1 | 1.07 |
| Fan 64 | 9,911 | 1 | 2 | 72,414 | 67,670 | 28.3 | 1.41 |
| Block 64 | 9,029 | 1 | 2 | 899 | 323 | 22.8 | 1.15 |
| Expr 64 | 6,990 | 1 | 2 | 35,772 | 6,179 | 26.0 | 1.34 |
| Branch 32 | 2,043 | 1 | 2 | 24,207 | 65,446 | 40.3 | 1.37 |
| Branch 96 | 5,307 | 1 | 2 | 82,127 | 524,328 | 161.3 | 6.66 |
| State 8 | 1,115 | 1 | 2 | 5,774 | 33,681 | 32.3 | 1.24 |
| State 16 | 1,847 | 1 | 2 | 15,533 | 1,272,321 | 380.3 | 6.30 |
| State 32 | 3,319 | 1 | 3 | 40,080 | 3,515,561 | 929.0 | 19.38 |

All 21 measured whole inputs at or below 4,096 bytes passed the existing
Silver membership command. Wider inputs are **Ada/SPARK probes only**.
GNATprove ran separately on these exact files under an experimental GPR.
Only application files are selected. This does not include Silver's
library, report acceptance, build or execution. Six completed State
whole jobs report an `INEFFECTIVE` warning at main.adb:6:14 for the unused
final X. The experimental policy keeps warnings visible. A warning is
counted separately from proof success.

### What changed inside the tasks?

Unused 64 still needs just 105 SMT tokens for each endpoint. A line
number in a comment changes its bytes. Yet the 65 work orders total
1,169,731 bytes and reports reach 202,029 bytes. In Block 1 through 64
the solver sees one logical application and its result range, 166 tokens
and five goal implications. Expr 64 imports 62 defining and 62 result
axioms even with `--no-inlining`. Fan 64 has 131 implications in the
goal. Branch N retains a choice and a joined X value per branch.
State additionally imports each cell's range. At N = 32 the CVC5 goal
has 67 implications. Z3 prints the lower endpoint with 259 preceding
assertions. Count syntactic premises separately from their mathematical
content. A conjunction may contain several facts.

All six N = 8 `--limit-subp` runs reproduced the two exact Update
solver inputs from the corresponding whole run. Unused 8 went from 18
dispatches to two and 4.22 to 1.05 seconds by omitting other work.
The focus reports cover only Update. For Branch and State at N = 2 and
4, `--proof=per_path:all` produced one leaf with the combined
`in_range (X + 1)` goal and retained the joins. Each task was four
bytes larger than either separate endpoint. Neither switch provides
automatic context reduction for this example.

### The concrete completion gap for #635

Open `measured/state-32-whole` in the [archive](probes.tar.xz). The
assignment is at p.adb:166:18. Under `obj/explore/measure/gnatprove`,
compare `p.spark`, `p__update/why3session.xml` and the three
`p.adb_166_18_range_check*.smt2` files with the captures.

| Endpoint | Solver | Bytes | Raw steps | Raw limit | Normalized steps | Result |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| Lower | CVC5 | 33,873 | 3,515,561 | 3,515,000 | 100,017 | unknown, resourceout |
| Lower | Z3 | 40,080 | 27,332 | 80,450,000 | 1 | unsat |
| Upper | CVC5 | 33,873 | 2,620 | 3,515,000 | 1 | unsat |

The report summary gives a maximum of one step for **successful**
attempts. CVC5 spent 18.15 seconds on the failed attempt. Z3 spent
0.019 seconds on the retry. The untouched vendor driver reproduced
the exact three saved inputs and Why3 session XML, taking 19.92 seconds
overall. The base control matches as well. This exposes a dependency on
the fallback solver for automatic completion. We found no invalid successful
answer or lost endpoint here. Checking a supplied certificate would still
require a faithful translation, coverage of both endpoints and a procedure
that always produces a proof. Keep that open in #90 and #91.

**Stopped probe.** In `measured/branch-256-whole` the 13,467-byte
source produced a 661,528-byte work order and the largest observed
input, `p.adb_774_18_range_check_1.smt2` (228,183 bytes, 13,161 tokens).
The observer copied it before CVC5 ran. At 70.026 seconds the harness
terminated the process group, with sampled tree RSS 826 MiB. No solver
result, final process usage or complete package report exists. The
zero completed dispatch records for that job exclude this in-flight
attempt. The larger State and focused 256 probes were left unrun.
This observation guard supplies no evidence of ultimate solver failure
or a necessary source limit.

## Which smaller argument would suffice?

For this exact grammar, induct on the declarations and then the statement
sequence. A digit literal fits Small. All inputs and initialized cells
start in Small. Copies preserve membership. An earlier function takes a
Small actual, has a checked body and returns Small. Only this result range
is needed at the call. Both arms preserve the invariant at each join.
The guard refines X to 0 .. 8, so adding one yields 1 .. 9 in Integer.
Even without the guard, 0 .. 9 plus one cannot overflow Integer.
The assignment's upper bound is the extra duty.

[Four independent CVC5 queries](controls.py) test just these facts.
The two guarded 133-byte QF_LIA tasks cost 94 and 55 raw steps.
Without the guard the lower bound passes and the upper bound has a
counterexample. Removing the guard from the original base source made
Silver reject the program and GNATprove report X = 9 at p.adb:5:18.
No reduced query was used to accept an application. The induction
requires a proved transfer at every edge. Arbitrary writes can invalidate
guards, and general expressions, loops, aliasing, call effects, generated
checks and elaboration need their own coverage and preservation arguments.

[Current.BoundedFragment](../../../../proof/Silver/Current.lean#L100-L101)
constrains each normalized check. Its
[tool contract](../../../../proof/Silver/Current.lean#L241-L267) assumes
completion. A native task can include caller facts, visible definitions,
symbols and locations growing with the application. One additional
branch raises the task from 105 to 156 tokens with the same increment.
The fixed-expression argument already fails there. This does not exclude
a different bounded decomposition. To establish one, relate every actual
producer transformation to a checked schema, derive and validate the
interface and frame for each original occurrence, and establish search
completion separately. Keep fresh whole verification and independent
membership. No admission, Oracle or production policy changes follow.

## Coverage and provenance

[The fixture recognizer](inventory.py) reads the original files before
consulting reports. It records every dynamic range site, signed addition,
literal, same-subtype copy, actual, result and function termination duty.
The static and same-subtype cases above need no separate dynamic range
obligation. There is no separate reported overflow row. The recognizer
justifies the safety of that omission in the fixtures. It does not prove
which frontend pass eliminated any particular check.

Across the 29 completed instrumented whole jobs, [the audit](audit.py)
matches all 134 reported range sites to the source and 268 solver leaves
to 269 attempts, including the retry. It separately checks 315 function
termination rows and 113 Why3 `Trivial` leaves. The latter count agrees
with the direct function-call count in Update. The XML alone does not
provide an occurrence-level explanation of those simplifications.
Reports, sessions and dispatch are cross-checked as multisets because
their order differs. [Six mutations](test_audit.py) remove a range, a
split, a trivial leaf or the successful fallback, change the formula or
alter the reported step count. The audit detected all six. These checks
exercise #632. They cannot exclude mistakes shared by the model and
producer.

* Source baseline `23c14e91a90b`, execution checkout `ac4519e3a9b4`.
  Both have Git trees `fe476f1c31c9` for src and `e4125828f743` for scripts.
  See `measured/tools.json` for executable hashes. The initial overlay
  version query lacked a capture directory, so its solver banners are
  unusable. The original driver's `controls/versions.json` records
  GNATprove FSF 16.1.0, Why3 1.8.2+git, CVC5 1.3.2, Z3 4.15.4 and
  Alt-Ergo 2.6.1.
* Managed Linux runs `20261220T092240-61b49dea0c3b` (stopped at the
  observation guard) and `20261220T092618-90d3308c1153` (controls and
  remaining small comparisons). Three workers reserved on CPUs 2–4,
  64 MiB stack. Each GNATprove command uses one worker as in
  [the application driver](../../../../src/silver.adb#L277-L283),
  empty object/session directories, no replay or shared proof cache,
  all units, flow and proof, level 2, 100,000 steps, timeout 0,
  memlimit 1,000, CVC5/Z3/Alt-Ergo, no loop unrolling or inlining.
  See [exact options and guards](measure.py). OS file caches were not
  flushed. Peak tree RSS and proportional memory (PSS) are samples
  roughly 20 ms apart. RSS can double-count shared pages. PSS
  apportions them. The per-invocation `cpu_s` from reaped children can
  miss server work. Use the explicit solver totals for solver CPU.
  Retained bytes sum the private report directory after each run,
  including saved tasks and excluding observer files and tool links.
* A [private overlay](overlay.py) copies the driver and links the pinned
  support files. [Solver launchers](observe.py) copy the dispatched
  SMT, invoke the original executable with the received arguments,
  forward the output and record Linux wait4 peak RSS and process time.
  The single Alt-Ergo negative-control `.psmt2` uses the saved file
  named by argv, without a second copy. The negative counterexample
  process sends two check-sat queries. A dispatch counts a process.
  Token counts omit comments and count parentheses and atoms separately.
  Driver requests for reason-unknown after conclusive answers produce a
  diagnostic in CVC5 output. The result and matching session are retained.

## Reproduce

From this evidence directory, check the saved inputs and regenerate
the full per-attempt and per-site JSON locally with Python 3.14.

```sh
scratch=$(mktemp -d)
python3 -B -m tarfile -e probes.tar.xz "$scratch" --filter data
python3 -B audit.py "$scratch/measured" "$scratch/controls" "$scratch/derived"
cmp summary.csv "$scratch/derived/summary.csv"
python3 -B test_audit.py "$scratch/measured" "$scratch"
```

For a new Linux experiment use the initialized Silver root, select
three available CPUs from the allowed mask and use fresh absolute
workspaces. Review the managed summary and headroom first. The top-level
runner queries the original version and ends its plan at Branch 256.
The archive includes the precise historical scripts under `stage` and
`followup`. A time guard terminates the measurement script with a
nonzero exit. Inspect the stopped job before running the independent
controls.

```sh
evidence="$PWD"
cd "$(git rev-parse --show-toplevel)"
python3 -B scripts/dev.py runs status --task '#623'
silver=$(python3 -B scripts/dev.py paths | python3 -c 'import json,sys; print(json.load(sys.stdin)["executable"])')
work=$(mktemp -d)
mkdir "$work/measured" "$work/controls"
ulimit -s 65536
taskset -c 2-4 python3 -B scripts/dev.py tool --task '#623' --jobs 3 \
  --workspace "$work/measured" --input "$evidence" --input "$silver" -- \
  python3 -B "$evidence/measure.py" "$work/measured" "$silver"
taskset -c 2-4 python3 -B scripts/dev.py tool --task '#623' --jobs 3 \
  --workspace "$work/controls" --input "$evidence" --input "$silver" -- \
  python3 -B "$evidence/controls.py" "$work/controls" "$silver"
python3 -B "$evidence/audit.py" "$work/measured" "$work/controls" "$work/derived"
```
