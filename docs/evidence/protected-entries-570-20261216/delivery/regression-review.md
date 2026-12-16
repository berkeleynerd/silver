# Independent Linux regression review for protected entries

December 16, 2026 · #419 · #574 · [PR #576](https://github.com/berkeleynerd/silver/pull/576)

**All 1,102 required methods are covered** at
`6318cbf5af2a55f43e4c69158c95f31846c9aa85`. I found no regression
blocker under the reuse provision in `development.md`. I credit 1,023
successful baseline methods and 79 fresh successes. The fresh run covers
75 baseline methods again and adds four. No method was removed, skipped,
left failing or counted twice.

## Runs and inventory

The full suite ran at `9fbbaa34d8a6bb5d298130b3ed8519960a0c58b6`.
After it finished, the same installation advanced to the delivery commit
above. Both incremental builds and both test runs succeeded on Linux
x86-64 with two managed workers on guest CPUs 4–5.

| Inputs | Build | Test | Passed | unittest seconds | Managed test seconds |
| --- | --- | --- | ---: | ---: | ---: |
| Baseline | `20261216T023200-c06f9ad37681` | `20261216T023516-be866205d0d6` | 1,098 | 14,611.519 | 14,623.876 |
| Delivery | `20261216T063944-116da85921bf` | `20261216T064015-beea39cad83b` | 79 | 832.477 | 846.598 |

The test launchers recorded a 65,536 KiB soft stack before and inside the
private mount namespace. They verified that an empty temporary fixture
had no enclosing Git repository and an initialized fixture used its own
Git registry. Both ran as uid 1000. I checked the commands, phase and
launcher exits of zero, terminal success events and individual outcomes
in the managed logs. The final events leave the return code null by
design. The first local result comparison failed on a Python interpreter
outside the checkout. The corrected comparison verified that path and
digest explicitly. I independently matched the same interpreter in both
receipts. This needed no test rerun.

I reconstructed discovery from the Git sources at both revisions,
including 43 inherited methods across five subclasses. I matched the IDs from
77 modules and 104 test classes against the two logs and the retained
and fresh lists in `regression-final.json`. The SHA-256 of the sorted
final method IDs as two-space indented JSON with a trailing LF is
`85583fbae48342e7c0226a5135c5d405a24c90cd1558516dc73b8d6bcf10aacb`.

Two earlier catalogue runs, `20261216T022706-4ee653ecc561` and
`20261216T023055-648224016cd6`, remain failed. Their sole failing method
`test_catalogue_is_json` passed after repair in
`20261216T023224-6012049dd245` and in the full suite.

## Applicability to delivery

I rehashed the 3,411 and 3,414 test inputs, both sets of 2,734 build
inputs and all 12 recorded tools. The only build input change was
`scripts/check_evidence.py`. Generated configuration, embedded runtime
sources, compiler and sample sources, catalogue, project and captured
Rosetta inputs agree. The delivery build found both binaries up to date.
The following SHA-256 values matched before and after each test run and
on independent readback. The managed test input list includes only the
first binary, so the launcher readings matter for the adapter.

| Binary | SHA-256 |
| --- | --- |
| `silver` | `c03511e76dffa85a675ea1158d77416619a94fbbcc694f74035a9d7c56d16cdb` |
| `silver_image_adapter` | `1161be2df766269a4fdb2d8e5c2478b81d388553967224b344e0512668416ec8` |

The 23 changed files comprise the auditor, two test modules, 12 Lean
modules and eight documentation or evidence files. I traced the changed
paths through their consumers. The following groups account for all 79
fresh methods.

- All 19 static task audit and 17 static task evidence methods passed.
  The four new controls cover the first ALI end marker (#579), advisory
  names and exact declaration spelling (#580), and non-ASCII owner and
  Why substitutions (#581). The driver method also passed. It imports
  fixture data and a helper from the edited evidence module.
- All eight static task execution methods and the protected manifest
  method passed. The changed Python checks enter the live audit through
  `static_task_sources`. The generic audit and production compiler do
  not execute those checks. The native inventory and report probes use
  unchanged inputs. The full run includes the #578 finite control for
  direct and wrapped calls with matching and mismatched entry headers.
- All 17 Lean source and 16 platform methods passed, covering the
  recursive scans, fixture copies and symlinked temporary directory.
  These see the final ALI, graph, width and projection changes, including
  the #582 clarification that caller uniqueness depends on the admitted
  source. The remaining Lean tests use synthetic modules or unchanged
  bindings, generator, toolchain, Lake and audit files. Provenance and
  managed-run fixtures supply their own synthetic checker files.

The retained manifest method covers 97 samples. The fresh method covers
six protected samples, including three persistent programs. The methods
check the original units against the proof and build snapshots. For the
persistent programs the observer checks streams, Linux thread count and
survival for one second, then terminates and reaps the group. This
establishes no scheduling progress or completion of a waiting call.

## Fixtures and scope

The managed map omits documentation. I compared 626 additional files
with both Git revisions, including the tutorial and the fixture sets for
#391, #416, #445, #511, #547 and #570. All matched. The #511 and #570
compressed blobs each decompress to the SHA-256 in their filename.
The #570 fixture reader uses only `records.json` and the blobs. Edits
to runtime metadata, reviews and prose do not affect it. The index
SHA-256 is
`7543f245a7497edecf7e1e2371824cbe24361b64640bf07c22b112de236c5022`.
All 129 distinct input and report digests across 13 cases resolve in
the unchanged set of 131 blobs.

I applied the proposed prose replacement to a copy of `docs/tutorial.md`
in memory. The sole tutorial consumer,
`test_native_tutorial_helpers_and_returning_reject`, extracts two Ada
lessons. Both remain byte-identical to the baseline after that edit.

| Lesson | Bytes | SHA-256 |
| --- | ---: | --- |
| `helpers.adb` | 340 | `b95fe3fc671deea37a47d8094780026867ad69758bdcc39b3f1b2928e007c02c` |
| `helper-input.adb` | 485 | `77f78780323244099b822adf1d08c2bcc492a43d43f614a68257d4e738690303` |

The proposed documentation edits were outside the delivery commit.
Preserve both lesson extractions and the manifest's specification file
when applying them. Check links, consistency and whitespace on the
actual documentation diff. Reassess any further change to a test input
or dependency.

This review establishes regression and sample coverage only. Complete
native proof and audit, integrated Lean correspondence and coverage
checks, and the owner's merge decision remain separate. I make no
native macOS claim.

The lead selected GPT-6.3 Astra at Extra High effort for this independent
review. Runtime model and effort, token usage and cost were unavailable
for independent confirmation. I used read-only inspection on guest
CPUs 4–5 and ran no builds, tests or proofs. The review took
5 min 11 s from 06:55:25 to 07:00:36 UTC on December 16.
