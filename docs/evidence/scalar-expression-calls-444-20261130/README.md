# Scalar expression capability: planning and first producer evidence

This packet supports #444 / milestone 29 and the first increment #461. It
contains bounded source/design analyses and experimental producer evidence.
It is not a complete native or Lean assurance checkpoint and does not establish
support for the planned language. The authorization is on main through PR #460;
the capability plan is in `docs/scalar-expression-calls.md`.

## Inputs and observations

The design analyses inspected compiler/proof sources at `21d96dbc3c`, which
match the governed sources on authorization main `91bc7c0074`; later intervening
commits changed records. The native and Lean designers selected Astra Max; the
scope/Rosetta analyst selected GPT-6.1 Sol Extra High. Runtime-confirmed settings,
token/cost measurements and individual analysis durations were not exposed.
Their reports are retained in `design/` and are planning judgments, not proof
results. The lead checked the actual producer records below.

The producer project files use the application switches in `src/silver.adb`:
GNAT 2022 mode, assertions and overflow checks; GNATprove all flow/proof and
reporting, level 2, cvc5/z3/altergo, 100000 steps, no timeout, 1000 MiB per solver,
no loop unrolling and no inlining. One worker deliberately matches the current
application proof recipe. Managed build runs reserve the available eight CPUs
and use `-gnatdM`; all workers inherit allowed guest CPUs 0–7. These are exploratory
projects, not canonical complete-helper checks or Silver-admitted applications.
The source files deliberately exercise proposed syntax before admission changes.

| Run | Outcome and actual scope | Managed elapsed |
| --- | --- | --- |
| `20261130T143038-51c75f636c21` | Success: eight Main-local functions, 8 termination flow checks + 5 division proof checks = 13. Four native `operator-reassociation` warnings and four matching SARIF open/warning/external records, for same-level `+`/`-`, `*`/`/`, `/`/`mod`, `rem`/`*`. No such record in the grouped, mixed-precedence, signed-mod or abs functions. | 7.08 s |
| `20261130T143214-aca15b11d907` | Failed build invocation: the managed tool appended `-j8` after `-cargs:Ada`, causing GCC to reject it. This is a command-construction failure, not a source rejection. | 4.25 s |
| `20261130T143238-c74ce3a14486` | Corrected build succeeds using `-gargs` after `-gnatdM`, returning subsequent worker flags to gprbuild. The frontend emits an ordinary warning recommending parentheses around unary-minus/mod. Compilation, binding and linking succeed; no execution/output claim. | 4.86 s |
| `20261130T143349-d84fe7f8d293` | Failed package probe: experimental Main placed a configuration SPARK_Mode pragma after its context clause. The original failed source is retained separately. | 4.61 s |
| `20261130T143431-526a05aa11cd` | Corrected package probe succeeds: 1 function termination check; one exact advisory in `ops~1.spark` at `ops.adb:4:19`; none in Main or from the folded specification constant. | 5.02 s |
| `20261130T143904-527a533b7cd9` | Seven new/affected Python auditor tests pass, including exact native/SARIF advisory metadata, source ownership, unchanged safety/termination counts, package policy and existing package rejection cases. This run covers the uncommitted Python/test bytes captured in its input inventory, before native parser completion. | 7.10 s |

The two failed attempts retain their failed outcomes. The managed elapsed figures
include preflight; they are not solver-only or complete feature timings. The
successful arithmetic and package proof reports are discovery evidence under
the experimental runner mode. The narrow report-policy extension and universal
source/semantic proofs still require canonical validation and independent review.

## Retention and reproducibility

`producer/input/` contains the first arithmetic source and project;
`producer/package-input/` contains the corrected three-unit source and project.
`producer/failed-main-pragma-placement.adb` preserves the rejected Main bytes.
Original project paths and commands are in each run's captured events. The
project output directories are relative to their original scratch inputs; this
packet is evidence, not an instruction to run in place.

`runs/<id>/` retains deterministic gzip copies of the managed event/input records,
logs and original native/SARIF/summary reports where present. Event records
capture the actual tools, resource settings, source inputs and outcome; successful
managed tool outcomes may have a null `returncode` in the finished event, while
the success event and retained output supply their actual completion status.
`artifact-manifest.json` identifies every compressed artifact's original path,
size and uncompressed SHA-256. Verify by decompressing and hashing those bytes;
no cache or binary attestation beyond the existing runner provenance is claimed.

## First implementation checks — 2026-11-30

Native parser candidate `94a5724dd6` builds in managed run
`20261130T144424-30445580a65b` with six workers on guest CPUs 0–5. The source
includes the typed interval `Absolute`, Ada precedence/sign levels, checked
left-fold tails and keyword charging in both work-budget scans. The separate
[independent association review](../../reviews/review-scalar-operators-association-20261130.md)
approves the pinned premise with explicit validation limits.

Test attempt `20261130T144603-b211fd858f50` executed no tests: the lead incorrectly
passed a full Python command to `dev.py test`, which appends unittest discovery
arguments. The corrected `-k` selection ran 17 test identities in
`20261130T144720-57725eaeef19`. It passed native advisory controls and ordinary
operator boundaries; five failure subcases came from two test fixtures: four
still demanded the intentionally superseded Main advisory rejection, and one
incorrectly assumed a body array-cell read retained its exact elaboration value.
Commit `faeaada8ae` corrects those fixtures and adds a source-limit grouping test.

Run `20261130T144824-da2a0cd7c0f3` passes both corrected test identities but the
new near-4096-byte parenthesized initializer raises `STORAGE_ERROR` at the
inherited 8192 KiB stack. This is a real candidate parser failure, unlike the
fixture/invocation errors. It blocks the expensive integrated checkpoint and is
being repaired without reducing admitted source capacity. These failed runs
remain failed. The initial failed build's `reports/` files are snapshots of
already-present reports, not outputs produced by that failed compilation.
