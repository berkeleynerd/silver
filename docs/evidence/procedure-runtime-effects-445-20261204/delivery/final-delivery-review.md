# Independent delivery review of procedure effects for PR #482

**I accept the private implementation and its Linux assurance for reviewable delivery of #445.** All 22 findings have accepted repair dispositions on the reviewed inputs. The remaining work is to publish the evidence and update the delivery records for #480, #483 and #445.

The reviewed private commit is `582016eecea2194f9de16a3a5b88e9bfebcebe8a`, tree `d1443f7257c58df64e4bc0792d4bcb6638b1040f`. Its proof tree is `82a3d534c11f17f58715c903f1c5686c49cd0276` from `c54005c848eea3c7a59e11be119f6cd6a821359f`. Its tests use the corrected draft tree `f0e54d788d1166b1bfe3afbedd2409ca11246e87`. Its Rosetta inputs and render match the staged application donor `a7ffe5a7843d59df38d1c3e3402167c83d26247c`. [Candidate input record][candidate]

## Native proof and provenance

Linux x86-64 run `20261210T234044-0433087b24bf` analyzed the full compiler and Silver-owned runtime on `6b9cd27ae11c8435e31e6cfdc98c918a2ea45ee0`. GNATprove and both wrappers exited 0. The managed journal records success at 23:54:58 UTC on December 10. I ran the candidate's source auditor against the retained raw reports. It recovered **2,171 flow checks and 20,286 proof checks, totaling 22,457 across 81 units and 1,436 entities**, and reproduced the remaining policy classifications. The SPARK records, SARIF and summary agree. [Full native receipt][native] · [Retained audit][nativeaudit]

I compared all 2,692 prepared inputs with the native checkout, all 154 tracked native inputs with the candidate's Git blobs, and all 12 executable hashes with the recorded tools. All three generated bindings agree between the native and application installations after substituting their respective checkout prefixes. All 85 retained originals match their canonical files, including each of the 83 reports bound by the completed provenance manifest. Its SHA-256 is `8371a9102097cc7754cd567a505105a44d3367dd8f44406ce1357c2249754e3a`. I also verified each member of both project archives and both focused-contract archives. [Native reports and cache records][native] · [Focused-contract records][contracts]

The command used level 2, all units and checks, warnings and checks as errors, cvc5/Z3/Alt-Ergo, a 60-second timeout, a forced project pass, four workers on guest CPUs 0–3 and a 16 MiB stack. It started with sessions and cached results. The observation cannot quantify hits on transferred keys. The repaired Output_Profile unit `20261210T134628-4c2d4aeabc7c` passed 773 flow and 5,641 proof checks across 337 entities. I matched all 176 changed declaration/body entries, including 73 in Output_Profile, and all seven additional named callers or exports to owners, locations and check counts in eleven successful focused reports. The three unproved checks in the earlier Output_Profile attempt remain in its historical record. [Focused coverage][contracts] · [Earlier native terminal][oldnative]

## Complete Lean proof and provenance

Linux x86-64 run `20261211T011330-276caae658ab` on repaired donor `c54005c848` built `Silver.Audit` with pinned Lean 4.34.1 and then freshly executed `Silver/Audit.lean` with warnings as errors. Both phases and the wrapper exited 0. The managed terminal records success at **02:35:20 UTC on December 11**. The run used incremental mode, detailed provenance, four Lake workers and four threads per Lean process on guest CPUs 4–7. The manifest records `clean_build = false` and `kernel_recheck = null`. [Complete terminal and archive][lean] · [Final manifest comparison][leanmatch]

I independently matched all **2,563** module names in the fresh audit log, each occurring once, to the complete candidate source inventory. The declaration audit covered **265,021 declarations**, including private and generated declarations by origin module. It reported exactly `propext`, `Classical.choice` and `Quot.sound`. I checked the build and audit commands, original worktree and authoritative source link, both tool hashes, and all four retained originals against their compressed and uncompressed hashes. All 2,673 captured shared inputs and 2,565 actual workspace files matched the private commit, including all 44 generated certificates and line chunks. Their union covers 2,717 distinct paths. I rehashed all **15,370 compiled objects and sidecars** in the original proof workspace and verified the presence of a compiled module for every audited source. The complete manifest SHA-256 is `5390c8eaff117e129ff5af312b6a8a0b9e63e229b88cbf01c6b7046b69254234`. [Original complete manifest][leanmanifest] · [Fresh audit log][leanlog]

The 18-target public/source run `20261210T224747-f66cbef8bada` on predecessor `9ebdabf10b` checked the selected/single/packed endpoints, physical workers, original package assurance and declaration-header witness. On the repaired donor, the six-target #500 run `20261211T003357-5415de8a5600` checked the parser-state and declaration candidates, Compose candidate, authoritative checks and bridge, and predicate validity source. It audited 1,245 modules and 204,709 declarations. I verified both receipts against their respective Git revisions. The complete repaired run above covers the public endpoints and witnesses on the final candidate. [Public/source targets][publictargets] · [Repaired six-target audit][leanfocus]

## Source correspondence and findings

The selected, single-file and packed public theorems retain their source-reader, interpretation and external tool premises. The physical procedure path executes once under the caller's actual immutable argument world and uses that invocation's formal results, private writes and ordered events. Its argument-shell conclusion covers each argument vector and admissible output environment. Every invalid argument-shell execution rejects, makes no output call and returns status 1 with empty emitted bytes. Returning Reject permits later statements, and a failed output retains failure status. The retained scalar package grammar has an empty event trace for its own installed procedures. The physical local and package bodies supply the event-bearing execution. The #505 witness explicitly distinguishes valid and invalid private writes and copy-back while preserving an unrelated sentinel. [Public theorems][endpoints] · [Source and world review][world]

| Findings | Repair and evidence reviewed |
| --- | --- |
| #484–#487 | The report policies track the owner of each dependency and eliminated Main claims. They restrict runtime Post to the three contracted operations, require the corresponding proved SPARK/SARIF witnesses at the owning specification, and check legal callers for copy-back and private-state overwrite advisories. [Native and Python reviews][report] |
| #488–#491 and #496 | Sample manifests supply normalized, source-owned per-routine inventories. Both auditors reject impossible Main Post and application Effects assumptions, including dependencies on local, package, imported and runtime routines. Corrected report and package advisory controls passed. [Inventory review][inventory] · [Application Effects review][effects] |
| #492–#495 | Generic binding and scalar/array initializer correspondence carries the validity observation and unrelated operation bits. The physical dispatch caller uses the returned scan. Its guard grammar and local binder scope are checked against the source. [Combined repair review][combined] |
| #497–#499 | Package body context clauses and complete metadata reach the physical consumer, including on early exits. Header and append witnesses cover zero-formal sentinels and positive windows. The post-prefix body workers take their procedure permission from the original routine kind. [Package and dispatch review][workers] · [Zero-formal review][headers] · [Public worker review][workerpublic] |
| #500 | I found a recurrence at `9ebdabf10b`. The four-module repair at `c54005c848` takes the Names tokens explicitly. The independent Compose closure has 903 modules and excludes the original Names binding and its certificate. The authoritative 943-module closure transports the complete declaration claim to the actual Output and Names source. Both source-policy controls passed. [Repair and original-token comparison][compose] |
| #501–#502 | Body equality covers the complete read flags, masks, operation sets and invalid-output hazard. The application projection preserves arbitrary source fields. Retained Sequence transports all five direct-operation bits through extraction and reconstruction. The repaired native unit, original-source proof paths and subsequent complete checks cover their respective obligations. [Body equality review][equality] · [Sequence review][sequence] |
| #503–#505 | Compose subtype lookup honors the runtime package prefix. The predicate reader carries the active mask and enclosing procedure permission through qualified and nested conditions. Retained ordinary, checked and installed calls operate on the same actual world, including Boolean actuals, output copies and persistent globals. The all-argument runtime theorem and separate raw-list theorem retain their original domains. [Qualified lookup, installed witness and public callers][world] |

The five #492 repair files, both #496 auditor files, all three #498 repair files and all four #499 worker files match their reviewed donors byte for byte. I also inspected the subsequent edits to the #493 array readers, which preserve both the cursor and query bit, and the #502 Sequence proof, which unfolds its local state update before distinguishing the chosen bit. The #501 raw-construction and projection theorems carry the arbitrary input flags through the returned application record. The later source-policy repair is covered by the fresh #500 controls. [Combined review][combined] · [Body equality review][equality] · [December 10–11 follow-up][world]

## Regression, applications and Rosetta

**All 919 regression method identities are accounted for.** The original full invocation `20261204T202354-e9f5ec42573c` had 915 passing and four failing methods. On this candidate, 855 original passes apply, seven disjoint methods passed on the rebuilt application compiler, and 57 passed on the exact candidate in `20261211T010359-e1dc2647d707`. I matched the latter run's command and per-method log terminal to every independently selected ID, including both the Compose independence check and the legacy audit-driver fixture. The test phase and both wrappers exited 0. The managed run finished at 01:12:45 UTC on December 11. I verified all 2,906 prepared file hashes, all 2,898 tracked candidate blobs, both installed binaries, 44 compiler objects and all 20 archive members. The per-method applicability review accounts for the changed compiler's diagnostic positions and linked data references. [Method-by-method reconciliation][methods] · [Final 57-method receipt][controls]

The successful seven-method retry `20261205T002040-21835df03729` covers ten original programs, 51 unit reports and 56 Image workspaces. I matched the three Rosetta programs and both extracted tutorial lessons with the sources in their compiled workspaces. The archived emitted catalogue also matches the candidate byte for byte. Independently calculated output agrees with each archived Rosetta result, including all four Boolean input pairs, all 13 lines of the 12-by-12 upper-triangular multiplication table, and all 100 Tau values. The tutorial exercises both ordinary printing and returning rejection. [Application receipt and original evidence][apps] · [Candidate catalogue][catalogue] · [Tutorial][tutorial]

I matched all 1,784 rendered file hashes from `20261204T195241-c4196922e3a9` to the candidate's Git objects and verified the successful twelve-method renderer fixture terminal. The supported set gains exactly `procedure-runtime-effects`. Across 1,576 ranked tasks, **Stage 1 grows from 94 to 95**. Logical operations moves from Stage 5 to Stage 1. Multiplication tables and Tau function were already Stage 1. Of 62 changed task pages, 59 change only the position line. The three source assessments account for the rest. [Stage assessment][rosetta] · [Rendered progression][progression]

## Scope and publication

The implementation supplies #477's bare zero-formal and input-only local procedure calls and existing output expressions, #478's path-sensitive invalid-output and returning-rejection summaries, and #479's source-owned package contexts, state effects and transitive procedure calls. The capacity argument uses a 29-byte shortest procedure, 141 local procedure slots and the shared 4,096-byte source bound. I independently recomputed the joint hidden-write maximum of 183,254,400 bytes and both filename-prefix maxima. The resulting per-report envelope of 264,041,915 bytes leaves 4,393,541 bytes in the 256 MiB buffer. The capability record assigns broader call edges, exits, arrays, String interfaces, package features and concurrent effects to their existing follow-ups. [Language rules][language] · [Capacity calculation][capacity] · [Capability and residual scope][capability]

The candidate still has development-status wording in the README, language, roadmap, tutorial, capability, report-capacity, assurance, trusted-boundary and stage-assessment records. Publication for #480, #483 and #445 includes integrating the repaired proof and staged renderer with the draft’s existing corrected fixtures, publishing the receipts and failed-attempt record, and updating those status passages, the PR and the issue dispositions. At the December 11 check the remote PR was a draft at `44bdd61966ec3634d61577e82d660015a3020d03`. The capability, all four increments, the stage and the 22 findings were open. Stage #483 still had Stage 5 on the board and the reviewed render puts it at Stage 1. Feature merge remains the owner's decision. [Draft PR #482][pr] · [Stage issue #483][stage] · [Roadmap][roadmap]

## Signature

Signed by the independent reviewer at 02:37 UTC on December 11, 2026, for commit `582016eecea2194f9de16a3a5b88e9bfebcebe8a`. The final review began at 02:00 UTC. The harness recorded `gpt-6.2-astra` with Max effort. Through the 02:36:38 UTC usage event, its counters for this round increased by 11,549,031 input tokens, including 11,165,184 cached tokens, and 47,326 output tokens. Billing data was unavailable.

[lean]: record/retained-composewhole1-500.json
[leanmatch]: record/composewhole1-candidate-manifest.json
[leanmanifest]: record/runs/20261211T011330-276caae658ab/lean-evidence.json.gz
[leanlog]: record/runs/20261211T011330-276caae658ab/lean-proof.log.gz
[leanfocus]: record/retained-composefocus1-500.json
[publictargets]: record/retained-world-publicsource4-505.json
[candidate]: ../regression/validation-inputs.json
[native]: ../native-project/run.json
[nativeaudit]: review-inputs/retained-audit.json
[contracts]: ../native-contract-coverage/run.json
[oldnative]: ../native-containing-recovery/original-terminal.json
[endpoints]: ../../../../proof/Silver/ScalarExpressionCurrentSourceEndpoints.lean
[world]: independent-review.md
[report]: ../../../reviews/review-procedure-report-repairs-1baf057332.md
[inventory]: ../../../reviews/review-procedure-effects-repairs-81aadb4406.md
[effects]: ../../../reviews/review-procedure-effects-496-a3a06a4276.md
[combined]: ../../../reviews/review-procedure-combined-ec337d9df7.md
[workers]: ../../../reviews/review-checked-package-worker-b021da8761.md
[headers]: ../../../reviews/review-metadata-append-498-33d32aac1d.md
[workerpublic]: ../../../reviews/review-procedure-context-499-ab89452d4b.md
[compose]: independent-review.md#compose-candidate-and-original-names-specification
[equality]: ../../../reviews/review-body-equality-501-repair.md
[sequence]: ../../../reviews/review-sequence-direct-uses-502-ab844752e7.md
[methods]: independent-regression-review.md
[controls]: ../regression/controls-582016eece.json
[apps]: ../executable-parser-repair/execution.json
[catalogue]: ../../../../catalogue/silver.json
[tutorial]: ../../../tutorial.md
[rosetta]: ../../../../rosetta/assessment-procedure-effects-20261204.md
[progression]: ../../../../rosetta/progression.md
[language]: ../../../../language.md#procedure-runtime-effects
[capacity]: ../../../procedure-runtime-effects-report-capacity.md
[capability]: ../../../procedure-runtime-effects.md
[pr]: https://github.com/berkeleynerd/silver/pull/482
[stage]: https://github.com/berkeleynerd/silver/issues/483
[roadmap]: ../../../../roadmap.md
