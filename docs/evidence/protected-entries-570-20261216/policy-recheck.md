# Independent follow-up on #419

2026-12-16 · PR #576 · #579, #580 and #581

I compared `989b319997314d9fd11ac990819381159204813a` with
`9079377f19cea04c8e9b77c6701ee743175edc9a`. **All three findings in
the earlier review are resolved by inspection.** I found no remaining
blocker in these checks or their regression controls. Line numbers below
refer to the reviewed revision of `scripts/check_evidence.py` unless a
test file is named.

- **#579 · ALI footer.** Lines 1111–1116 require the exact final tuple
  `("GG", "EK_END_MARKER")` and forbid the marker kind in every earlier
  graph row. In `tests/test_static_task_evidence.py` lines 101–109,
  127–140 and 153–157, the two phase copies match. The controls require
  both readers to reject an earlier marker with or without extra payload
  in either Main or the package.
- **#580 · Advisory names.** Lines 872, 893–899, 930–944, 1282–1293
  and 1364–1371 limit initialization and unused-variable names to the
  ASCII identifier grammar and 4,096 bytes. The no-effect template uses
  the original spelling at the declaration coordinates in the tab-expanded
  specification. In `tests/test_static_task_audit.py` lines 311–348, the
  controls pair the `overwrite2` warning with matching SARIF and also
  exercise a procedure specification. They cover positive cases, doubled
  or trailing underscores, 4,097-byte names and changes of case in the
  action name or template.
- **#581 · Selected identifiers.** Lines 1196–1204, 1250–1262 and
  1312–1329 require ASCII before comparing folded application owners,
  selected Why theories, call names and modules. The preliminary module
  suffix filter only selects candidates. The absolute dependency path
  allowance is unchanged. In `tests/test_static_task_audit.py` lines
  97–124, the `mailbox2` control starts with the original reports and
  separately substitutes U+212A for `k` in the paired entity and SARIF
  owner, theory, short name and module, restoring each input afterward.

The lead selected GPT-6.3 Astra at maximum effort. The static review
took about one minute, 02:51:51–02:53 UTC on December 16. The effective
backend and effort, token usage and cost were unavailable for independent
confirmation. I ran no tests, build or proof. This review excludes Lean
changes, integrated validation and the merge decision.
