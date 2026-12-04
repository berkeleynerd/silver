# Call-free predictive reader focused evidence

Linux x86_64. The native source inputs from all seven prepared managed snapshots match Git `1e3300b055`. Each complete canonical `--subprogram` scope has one enabled (`all`) owned entity, no skipped flow/proof or pragma-assume records, proof progress and final policy (`--mode=all`, level 2, cvc5/z3/altergo, 60-second per-prover timeout). The two five-worker scopes ran on CPUs 1–5 during the external #464 control; subsequent scopes used CPUs 0–5. Lean retains CPUs 6–7. Managed events and original reports are under `.git/silver-runs/linux-x86_64/78cde64c3e47f2cb/runs/`.

| Run | Helper | Workers | Flow | Proof | Seconds |
| --- | --- | ---: | ---: | ---: | ---: |
| `20261130T161545-bf1efc3f5fb4` | `Group_Mark_Step` | 5 | 3 | 35 | 32.94 |
| `20261130T161622-3105b674eb57` | `Group_Mark_Model` | 5 | 2 | 6 | 25.35 |
| `20261130T161706-374dc2856a2e` | `Group_Contains` | 6 | 2 | 15 | 25.65 |
| `20261130T161736-39e8ac40aa8c` | `Valid_Group_Cursor` | 6 | 1 | 1 | 24.42 |
| `20261130T161803-f361369b4e30` | `Indexed_At` | 6 | 7 | 30 | 61.00 |
| `20261130T161908-d28eac204cf2` | `Image_At` | 6 | 2 | 21 | 60.82 |
| `20261130T162011-d32c68461cd0` | `Character_Condition` | 6 | 2 | 12 | 43.29 |

The first call-free candidate passed the 74 historical admission controls and five focused dispatch tests. Subsequent static review identified a remaining malformed nested-input route when calls are enabled. For F : Boolean → Integer, let Q0=Missing and Q(n+1)=(F(Qn)). If the selected Integer payload fails, the unmarked-group Boolean fallback could enter the same F body of syntax again at each level. The call-free correction `5fddc06a9f` selects the underlying type or marked Boolean group before reading its payload, and guards the String operand step before any descent. It builds in `20261130T162123-968ed63ac660` with six auto-allocated workers. Further behavior/complete helper proofs, universal call-free agreement and later nested-call depth controls remain separate.

## Typed-head checks and retained failed helper

All 141 captured native source files in these three prepared input maps match
`5fddc06a9fef9fb530137eecdc844b4f961783a6`. Each selector covers the complete
helper, with one owned entity enabled for `all`, proof progress and empty
`skip_flow_proof`, `skip_proof` and `pragma_assume` lists. All three use the
canonical final policy: `-U --mode=all --report=all --warnings=error
--checks-as-errors=on --level=2 --prover=cvc5,z3,altergo --timeout=60`, with six
automatic workers on CPUs 0–5. These policy and coverage observations do not
turn the failed helper into a success.

| Run | Complete helper | Flow / proof records | Outcome | Managed seconds |
| --- | --- | ---: | --- | ---: |
| `20261130T162607-1e269cef5f2d` | `Relation_Operand_At`, line 3854 | 6 / 29 | Success | 79.82 |
| `20261130T162730-065ca6e9bac2` | `Relation_Model`, line 3934 | 2 / 24 | Success | 152.67 |
| `20261130T163006-dbc55556891e` | `Read_Relation_Into`, line 4294 | 2 / 148 | Failure | 1,071.52 |

The last run has exactly one unproved `VC_ASSERT` at
`silver_output_profile.adb:4756:32`, the final merged
`Result = Relation_Model (...)` equality. All seven branch-local
`Result = Expected` assertions discharged, including the invalid and Character
exits. The original report records time and memory limits. The existing managed
diagnostic at 16:49:51 UTC directs preserving the full postcondition and
transporting those established equalities through `Lemma_Condition_Equality`
before another complete-helper run. The successor `67a4db6f18` adds those
transports while relocating the single shared numerical grammar. Its successful
build and regressions below are separate evidence; its complete-helper proof
is still outstanding at this checkpoint.

The two successful runs' artifacts already exist in this packet and are not
copied again. The failed run retains its events, native log and original target
`.spark`, SARIF and text report under `runs/<id>/reports/0/`; earlier
`previous-reports/` snapshots are not treated as this run's output. A later
`--limit-line` diagnostic remains experimental and cannot replace a canonical
complete-helper check.

## Equality transport diagnostic and subsequent complete-helper failure

Both later native input inventories contain 141 source files matching
`67a4db6f188bb69a15f82224282125ef892ae693`. The diagnostic
`20261130T165906-be269b1d0cec` succeeds in 765.41 managed seconds with six
automatic workers on CPUs 0–5. Its direct `tool -- gnatprove` invocation uses
`--limit-line=silver_output_profile.adb:5414` and remains **experimental**.
The original target report contains exactly two proof records: the line-5414
`VC_ASSERT` and its `VC_PRECONDITION`, both proved. Its 743 flow records, broad
entity metadata and global log summary of 2,099 checks do not establish complete
helper coverage. Original events and log are retained under
`runs/20261130T165906-be269b1d0cec/`, with target reports in its
`exploratory-evidence/0/` directory.

The following canonical complete-helper check
`20261130T171223-4a59cf2d1e3d` **fails** after 1,244.19 managed seconds. It
selects `Read_Relation_Into` at declaration line 4945 with five automatic workers
on CPUs 0–4 and the same final policy listed above. Its one owned entity is
enabled for `all`; the report has proof progress, 2 flow and 155 proof records,
and empty skip/pragma-assume lists. Exactly one assertion remains unproved:
`silver_output_profile.adb:5314:21:VC_ASSERT`, a false-flow slot equality.
The seven transport calls, final line-5414 assertion/precondition and helper
postcondition discharge within this failed run. Those conditional downstream
proofs do not discharge the earlier assertion or establish the complete contract.
The failed run's original selected-unit report, SARIF, text report, input events
and log are retained under `runs/20261130T171223-4a59cf2d1e3d/`.

The native owner is isolating the remaining obligation. This checkpoint claims
neither a successful complete relation reader nor readiness for integration.


## Slot refinement repair and final complete-helper success — 17:58 UTC

The first `Refine_Slot_Into` candidate, canonical run
`20261130T173536-616fb84c7f01`, failed in 22.174 s with SPARK E0007: its
subtype constraint depended on variable input `Flow`. Its uncommitted native
body hash is retained in the focused index; it is not the repaired commit.
The successor uses the immutable ghost entry copy's inferred constraint.
The failed run's native log supplies the E0007 diagnosis; reports retained by
the runner after that front-end failure are not claimed as fresh proof output.

| Run | Actual selected scope | Result | Managed seconds |
| --- | --- | --- | ---: |
| `20261130T173706-5abc8a23593c` | Complete `Refine_Slot_Into`, declaration line 4401 | 1 flow / 7 proof records discharged | 24.727 |
| `20261130T173759-1d90b675f994` | Experimental caller probe, line 5329 | Three selected proof records discharged | 43.242 |
| `20261130T173909-fceac5e5128f` | Complete `Read_Relation_Into`, declaration line 4959 | 2 flow / 157 proof records discharged | 1,152.854 |

All three successful runs' 141 captured native source hashes match
`ded2917441127e6fd8d5a511ec041f43b4517cba`. Its
`src/silver_output_profile.adb` SHA-256 is
`a7f87d12a52e39916ed313b225fc52cd77cbb1c2daa6ae9e15a889f4fbefb6e5`.
Both complete helpers use the canonical policy above, one selected owned entity
and `PROGRESS_PROOF`; every flow/proof record is informational and discharged,
with empty skip-flow, skip-proof and pragma-assume lists. Both exit zero.
The experimental probe's finished return-code field is null; its native-tool
phase-end records zero. Its selected range check, model-call precondition and
false-flow assertion do not independently establish complete-helper coverage.
All four attempts used five automatic workers on CPUs 0–4.

The repaired caller's postcondition, false-flow equality and final model-call
checks pass. Earlier failed runs remain failed. Events, native logs and target
SPARK/SARIF/text reports are retained once under each run ID, preserving
`reports/`, `focused-evidence/` and `exploratory-evidence/` labels. These are
Linux x86_64 focused results with existing caches; the later compiler build,
81 selected regressions and feature-wide native/Lean assurance remain pending
at this checkpoint. No validation was launched to collect these records.
