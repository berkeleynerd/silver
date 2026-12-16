# Independent review of the protected entry ALI proof

2026-12-16 · #419 · #573 · [PR #576](https://github.com/berkeleynerd/silver/pull/576)

I compared [4e63cf6be85e3983436dc9afe32bedf2eaa5439f](https://github.com/berkeleynerd/silver/tree/4e63cf6be85e3983436dc9afe32bedf2eaa5439f)
against `9dfe91205c1a3ceb4521c5891562d009d2c5e8f4`. **I found no blocking
discrepancy in the published ALI reader and queue census on the documented
domain.** The explicit theorem joining the assessment to the sole source
caller is pending. All line references below use the published pin unless
marked as scratch.

## One qualification

The comment on `StaticTaskAliCensus.lean` lines 212–214 says a second
caller fails. The generic `audit_sound` proves agreement with its supplied
environment. Give an abstract package environment two distinct workers
both targeting 2, and a matching census can include two one-target sets.
The retained `two-callers` ALI illustrates that shape, including the same
queue operand zero as the valid mailbox. The stronger statement holds
for an admitted original because its two workers must cover both actions.
Qualify the comment as rejection of a second caller **against that
inventory**. The theorem itself needs no correction.

## Published source and proof

- **Original inputs.** The [driver](https://github.com/berkeleynerd/silver/blob/4e63cf6be85e3983436dc9afe32bedf2eaa5439f/src/silver.adb#L636-L666)
  checks the package, assesses the packed pool, metadata and workers,
  then assigns Main's ceiling status only on success. `ProtectedToolRoute`
  lines 218–244 and `StaticTaskProjection` lines 20–26, 55–71 bind
  that assessment to the selected job, stem and workspace-relative paths.
  `StaticTaskAliProgram` lines 61–92, 179–225 recover both successful
  reads and the checksum and release equalities from success with those
  inputs. The public SPARK `Assess` contract specifies filesystem effects.
  The functional comparison relies on the reviewed body interpretation.
- **Names and bounds.** I checked `silver_static_task_evidence.adb`
  lines 19–101 against `StaticTaskBoundSource`, `StaticTaskAliEntries`
  lines 19–96 and `StaticTaskWidths` lines 57–130, 144–225. The second
  introducer uses the same packed offset, trivia, identifier and folding
  operations as admission. The call occurrence spells its resolved action.
  The object queue name saves one byte over the callable type name.
  Disjoint source spans bound worker names. The source argument supplies
  room in 4,112-byte words without limiting line length or field count.
- **Streaming and selection.** Native lines 103–178 and 404–460 match
  `StaticTaskAliBytes` lines 18–142, 170–249, 376–427 and
  `StaticTaskAliTail` lines 42–105, 205–224. The first five fields
  survive reuse of slot six. Delimiters and simultaneous EOF finish an
  active word exactly once. Resetting the step suffices because every live
  kind, count and required target is overwritten before use. An overlong
  selected word cannot pass by prefix. The middle of a globals row can
  contain arbitrary fields before the first exact `ENTRY_CALLS`. The count,
  optional target and complete trailer must then match through row end.
- **One scan.** Native lines 205–401 check the header, exact footer,
  direct-before-lock order and complete arrays. In `StaticTaskAliNative`
  lines 20–110 the two projections advance on the same physical rows.
  The ordinary graph projection alone skips queue and globals rows.
  The combined dispatch checks them, and header or finished states cannot
  consume an extra graph record. The native caller already checked `GG`
  when entering `Entry_Match`. The Lean test includes that guard.
  `StaticTaskGraphSource` lines 41–460 reconstruct the body with those
  fragments. The byte equality and the interpretation of the fragments
  each matter.
- **Necessity.** In `StaticTaskAliNative` lines 283–306, `readUnit_entries`
  needs lexical `Ali.Layout` for the final file. It derives byte agreement
  with phase one and the census from success. It assumes no producer census.
  `StaticTaskAliCensus` lines 79–113, 165–220 account for every selected
  row, including duplicate, missing and malformed records even if both
  phases have the same edit. For entries, Main needs one globals row
  with an empty entry-call set. The package needs one queue row and
  five globals rows.
  Procedure-only jobs reject queue rows and leave globals unselected.
  Unrelated tags and opaque intermediate fields are outside this claim.
- **Sufficiency.** `Graph.Printed` and `Evidence` retain the producer
  layout, physical census, paired bytes, shared release and checksum,
  distinct owner names and stable observations. `report_match` derives
  assessment success under these premises. The existing distinctness
  premise is documented in `docs/static-tasks.md` lines 228–233.
  `Native.refines` is restricted to the printed layout. The converse
  for entry records above does not give a general equivalence on damaged
  files. Authentic issuance for the original job and runtime behavior
  remain [external premises](https://github.com/berkeleynerd/silver/blob/4e63cf6be85e3983436dc9afe32bedf2eaa5439f/docs/trusted-boundary.md#static-task-boundary).

## Advisory on the uncompiled scratch join

I inspected `ali-join-assessed.lean` with SHA-256
`1bb8449c5b0a71eb910a8f511c651809c98ce6dd52745b238a2e733266a801fd`.
Its two proposed theorems are absent from the reviewed pin. The argument
looks sound by inspection. `ali_barrier` links the declaration discriminator
to `Inventory.barrier_iff`. `ali_entry_caller` uses the same lookup as
`ReportsMatch` and lexical layouts for both final streams. It combines
`accepted_reads`, `readUnit_entries` and `package_records` with
`Inventory.entry_source` and `path_is_direct`. The ordinal comparison
works in either declaration order. I checked the different orders in
the retained `mailbox2` and `keyword2` files.

The worker in that conclusion is the logical caller. `StaticTaskPrefix`
lines 144–155 dispatch the queued worker's target on the retained store
and attribute its visit to that worker. `StaticTaskQueue` lines 117–171
and 188–197 keep the servicing owner separate. Neither the ALI nor this
join proves runtime service, fairness or storage availability. Compilation
and review of the integrated join remain open.

The lead selected GPT-6.3 Astra at maximum effort. Static review took
4 minutes 4 seconds, 02:58:18–03:02:22 UTC. I could not independently
confirm the effective backend or effort, token usage or cost. I ran no
build, tests or proofs. Integrated assurance and the merge decision are
outside this review.
