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
