# Who gets the key?

[Factory research](../../research/factory.md) · [Pilot #644](https://github.com/berkeleynerd/silver/issues/644) · Linux x86-64, 2026-12-19

**All six applications passed Silver's automatic checks. Four gave the
wrong answer.** The first two rows agreed with every expected example.
The other four each have a concrete counterexample. All six kept every
observed result in 0 .. 2. A range check alone would have missed every
deliberate mistake.

| Application | Matching examples | First difference (owner, claimant) | Expected | Observed |
| --- | ---: | --- | ---: | ---: |
| Baseline | 15/15 | None | | |
| Comment only | 15/15 | None | | |
| Give to the other player | 13/15 | Grant (0, 1) | 1 | 2 |
| Always refuse | 13/15 | Grant (0, 1) | 1 | 0 |
| Take player 1's key | 14/15 | Retain (1, 2) | 1 | 2 |
| Accept an invalid player | 14/15 | Refuse (0, 3) | 0 | 1 |

## Replay the comparison offline

From this directory, with Python 3.11 or later, run

```sh
python3 -B review.py observations.json
python3 -B review.py observations.json --json
python3 -B test_review.py -v
```

The first two commands read the same data. A zero exit means the
comparison ran, including any displayed differences. A missing file or
changed comparison scope yields exit 2. The JSON error includes a reason.
For example, proposing that only player 1 is eligible gives
 `requirement changed (eligible), review before comparing`.
The tests require the exact six differences across 90 observations.
The commands need no compiler, network, agent or external package.

## What crosses the boundary

1. [The requirement](requirement.json) was fixed in
   [db01cd622a](https://github.com/berkeleynerd/silver/commit/db01cd622a698b5033af8a169ab41f412f471626)
   before writing the program. It includes all definitions, assumptions
   and expected outcomes. There are no imports. The three named clauses
   cover two successful grants, three refusals and ten occupied cases in
   this table. The broader rule covers signed 32-bit claimants.
2. [Main](main.adb) calls Pickup and prints the previous owner, claimant
   and result. [Each edit](variants.py) creates a separate application.
   [The collector](observe.py) writes each original unit into a fresh
   directory, runs `silver compile`, checks the published source bytes
   and applies [Silver's existing auditor](../../../scripts/check_evidence.py)
   to Main and four runtime units. It runs the emitted executable and
   rechecks the hashes. The collector never reads the requirement.
3. [Observations](observations.json) carry tool identities, the recorded
   proof policy and one entry per application. Each entry has the
   auditor's counts, SHA-256 digests of source, project, reports and
   executable, and the exact output. A compilation, audit or execution
   failure interrupts collection. Use a fresh output directory every time.
4. [The reader](review.py) compares the separate inputs and emits a
   receipt. It includes both input digests, scope, assumptions, omissions,
   every tested clause and every disagreement. New captures are marked
   unchecked. Differences in executable or report hashes are visible.
   Changes to the toolchain, audit counts, project, runtime, application
   source, expected inputs or rule stop this fixed comparison. Inspect
   the diff and establish applicability before choosing a new reference.

The [tests](test_review.py) also exercise dropped evidence, an altered
transcript, changed eligibility, removed inputs, a weaker clause, an added
assumption and a simulated timeout field. A timeout is inconclusive.
An unrelated failure earns no credit for catching a game bug. A separate
manual check omitted `main~1.spark` from a copy of the last report set.
The native auditor rejected the missing unit.

## What ran

[9a24580487](https://github.com/berkeleynerd/silver/commit/9a2458048792e76c1b8014836efb96dfdf232b46)
contains the program, controls and collector. The provisioned
[Silver installation](https://github.com/berkeleynerd/silver/commit/d34b71aa4ae70f0bbc3d3b76a5835f05bf783171)
had identical compiler, scripts, tests, manifest and project sources.
It used the same compiler binary as the [composition study](../composition-601-20261218/admission.json).
The first draft tried to initialize a function local from a formal.
An admission check rejected it under the [function rules](../../../language.md#small-nonrecursive-scalar-functions).
The measured program initializes to zero and assigns inside the body.

Managed run `20261219T113351-f1798449deee` succeeded with one worker
on guest CPU 7. The six serial proof-backed builds, audits and executions
took 64.38 seconds within an 80.26 second managed run. Each had a fresh
application workspace on an existing installation. No cold-cache claim.
The recorded GNATprove FSF 16.1.0 invocation used one job, 100,000 steps
and the compiler's application policy. All six audits counted five units,
20 flow checks and 51 proof checks, except the subtraction variant with
52 proof checks. The two initialization advisories concern the initial
values of Result and After. The audit also records three Image advisories.

Afterward the lead matched all 17 managed input digests and 15 artifact
digests per application and rechecked all six report sets. This folder
retains the counts, digests and stdout. Raw reports remain local.
A fresh run is needed to regenerate them. The compiler, Lean proofs and
regression suite were unchanged and received no new whole-project audit.
No independent reviewer participated in this pilot. The effective model
revision, effort, token use and cost were unavailable.

## Collect new observations

From a provisioned Linux checkout with matching tools, inspect
`python3 -B scripts/dev.py runs status` and choose an available guest
CPU and idle installation. If using a separate installation, set `d`
before switching to its root. The following uses the measured CPU.

```sh
set -eu
ulimit -S -s 65536
d="$PWD/docs/evidence/factory-pickup-644"
art=$(python3 -B scripts/dev.py paths --field artifacts)
silver="$art/compiler/bin/silver"
out=$(mktemp -d)
taskset -c 7 python3 -B scripts/dev.py tool --task '#644' --jobs 1 \
  --resource-reason "host's eight-CPU allocation, serial application comparisons" \
  --workspace "$art" --workspace "$out" --input "$d/main.adb" \
  --input "$d/variants.py" --input "$d/observe.py" \
  --input "$PWD/scripts/check_evidence.py" --input "$silver" -- \
  python3 -B "$d/observe.py" "$PWD" "$silver" "$out/run"
python3 -B "$d/review.py" "$out/run/observations.json" --json
```

Paths embedded by bootstrap can change the compiler digest on another
installation. Compare the recorded tool identities and options explicitly
in that case. The reader intentionally declines a like-for-like comparison.

## Limits

The pilot tests one sequential operation for owners 0 through 2 and
claimants −1 through 3. Matching examples leave other claimants open.
A caller could still supply the wrong identity. No live authentication,
concurrent pickup, progress, routing, whole-game proof or machine-code
correspondence was checked. No Gold or Platinum proof was attempted.

The same author prepared the research requirement and the implementation.
Committing them in order makes changes visible. It cannot establish
independent judgment. Even whitespace in the requirement changes its
digest. The report reader trusts the local collector and the recorded
inputs. A digest cannot authenticate a producer or establish truth.
Use the native checks and retain the [existing trusted boundary](../../trusted-boundary.md).
