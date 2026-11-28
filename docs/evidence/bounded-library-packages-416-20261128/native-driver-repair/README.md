# Driver and package arithmetic repair for #416

The interrupted Linux compiler run exposed six medium or low obligations, seven compiler flow warnings and thirteen advisory records outside the current compiler rules. The original report snapshot covered 30 of 81 units. The two units containing the five repaired span readers had yet to emit their reports. [Interrupted audit diagnosis](../native-span-repair/20261128T140741-60c556e533e0/diagnosis.md)

Commits `fe98c02480` and `ce9614e5de` implement the driver and arithmetic repairs on the same tracked native baseline as primary integration `d23c1cb7c3`. The working tree retained the previous complete-audit namespace. Focused checks used the managed final-policy namespace with level 2, CVC5, Z3, Alt-Ergo and 60 seconds per proof attempt.

## Arithmetic and source correspondence

Commit `fe98c02480` inserts one pair of parentheses at each of nine expression sites. Removing just those pairs reconstructs all five original source files exactly. Each pair groups the first operation in the original GNAT left-to-right association. [Line and byte comparison](association-comparison.json)

* `Pack` receives three nonempty source strings. Its existing `Fits` guard bounds their combined length at 4,096 before the postcondition and body compute the offsets. The specification-plus-body sum is at most 4,095, and adding Main yields at most 4,096. All three source slices and all buffer bytes remain covered.
* In both binding tables `Formal_First > 0` and `Formal_First <= Parameter_Count` precede the subtraction. The remaining inclusive count is at most `Parameter_Count`, bounded by 585. Invalid metadata still follows the original short-circuit paths.
* `Has_Explicit_Output` uses the same guarded count relation. When its quantified range is evaluated, `Formal_First + Count` is at most `Parameter_Count + 1`, or 586. Subtracting one recovers the original inclusive last formal. The guards still apply to arbitrarily formed metadata.

The representative complete `Pack` selection passed 2 flow and 55 proof checks in 25.002 seconds with eight workers. Its raw report contains no reassociation advisories. The earlier unit report contained five such records for the `Pack` body and its postcondition. The representative selection captured the initial driver candidate. The expression files match `fe98c02480`. The semantic workstream owns the corresponding typed-source and certificate revisions. [Representative Pack packet](20261128T171826-5bc96dbac316/summary.json)

## Compiler driver

* `Lower_Name` now constructs a complete one-based character array with an iterated aggregate. Each index `I` still reads `Name (Name'First + (I - 1))` and applies the same lowercase operation. The unchanged precondition admits non-one-based and null strings. Empty input produces the same `1 .. 0` result and executes no component expression.
* After the supplied path has passed `Valid_Path` and the source requests an imported package, the driver slides that path into a one-based local string. `Sibling_Prefix` then receives the same bytes as the validated path, including any directory separators. The trusted argument interface and the initial read of the source file keep their existing contracts.
* The proof-only precondition of `Publish` now carries the three valid package paths established by the earlier runtime guard. All output labels, path values and their order are unchanged. On that branch the longest label plus path is bounded by 4,119.
* `Read_Package_Proof` owns the last index and read flags for the package proof while continuing to use the shared report buffer. It checks and records the package result before the Main read reuses that storage. Its old raw-report, projected-policy and successful-read requirements are preserved.
* `Same_Package_Sources` owns one 4,096-character scratch buffer. It rereads the specification and body in the original order. Its success record now also compares the actual returned slice to the bytes captured by the read operation. The original exact comparisons with each expected unit remain in place. Early returns still report failure and the Main-source observation retains its own buffer.

Moving the scratch variables into the helper initially left the returned slice and length unused after each read. GNATprove discharged its nine proof checks and raised four flow warnings. Reading each returned slice in the exact-byte evidence eliminated all four. The complete helper then passed 3 flow and 13 proof checks in 29.521 seconds. Neither attempt changed the actual read order, loaded sources or runtime success decisions. [Initial candidate diff](initial-driver.patch.gz) · [First attempt](20261128T172003-3fdd22af54c8/summary.json) · [Repaired complete helper](20261128T172144-c973f1830eb6/summary.json)

## Independent review

A reviewer at runtime-confirmed GPT-6 Astra Max accepted exact native target `5f36ac112b..ce9614e5de` with no material source finding. The review verified the five arithmetic files differ only by parentheses, the existing guards bound all intermediate results, and the driver retains its full input domains, read order, raw and projected package evidence, output labels and exit behavior. It also checked that `Publish` receives the three constant path facts from the existing executable guard. No external contracts or auditor rules changed.

The reviewer independently rechecked all 15 retained raw artifact hashes for the representative `Pack`, first failing scratch attempt and repaired `Same_Package_Sources` runs. It required complete driver coverage of the changed helpers and callers plus evidence for `Has_Explicit_Output` and both `Valid_Metadata` predicates. Source correspondence and complete compiler verification remain independent gates. The review ran from 17:23:33 to 17:26:34 UTC on 2026-11-28, a measured 181 seconds. The reviewer reported token and cost measurements unavailable.

## Complete focused units on the final native inputs

All five containing units passed using the same 2,671-input manifest on `ce9614e5de`. Each run received eight automatic workers on CPUs 0–7, with the heavy Lean work held for a separate compute window. The reports have full coverage for every listed entity, completed proof progress, empty skip and assumption-pragma lists, and only informational flow and proof results. The raw SARIF invocation for each unit matches its actual successful command.

| Unit | Entities | Flow | Proof | Seconds | Run evidence |
| --- | ---: | ---: | ---: | ---: | --- |
| Driver | 15 | 44 | 220 | 593.953 | [172247-cc326310942d](20261128T172247-cc326310942d/summary.json) |
| Application report metadata | 22 | 42 | 67 | 14.245 | [173252-afb5b4127984](20261128T173252-afb5b4127984/summary.json) |
| Function bindings | 6 | 8 | 57 | 15.006 | [173310-60d83182a208](20261128T173310-60d83182a208/summary.json) |
| Procedure bindings | 6 | 8 | 57 | 15.171 | [173329-f4db982e7710](20261128T173329-f4db982e7710/summary.json) |
| Application units | 7 | 12 | 69 | 13.173 | [173348-19caaf1ee7cb](20261128T173348-19caaf1ee7cb/summary.json) |

The five units establish **114 flow and 470 proof checks across 56 entities**. Their managed commands sum to 651.548 seconds. The earlier complete-helper probes are counted separately. Across all eight attempts, all 40 compressed artifacts round-trip to their recorded sizes and digests. Every retained input and tool record was reconciled on its own run. Only the driver source differs between the two input manifests. The private final manifest and the 12 tool binaries were independently rehashed again at handoff. [Aggregate verification](focused-verification.json)

The driver report proves the `Sibling_Prefix` call precondition at line 710 and the three concatenation bounds at lines 487–489. `Lower_Name` passed 2 flow and 15 proof checks with its original postcondition, including its pointwise character relation. `Compile` passed 16 flow and 98 proof checks with the new `Publish` precondition at its actual call site. Neither the seven ineffective-output diagnostics nor the imprecise array-initialization advisory appears in the final driver. [Driver rows and complete entity inventory](20261128T172247-cc326310942d/summary.json)

Both `Valid_Metadata` predicates passed 2 flow and 17 proof checks each. `Has_Explicit_Output` passed 2 flow and 1 proof check, with `View` and its wrappers included. The final `Pack` passed 2 flow and 55 proof checks in its containing unit. Across the five final reports there are zero reassociation advisories and zero array-initialization advisories. The remaining tool messages comprise seven recursive-contract advisories, six numeric-variant advisories, three exact pinned vendor big-integer validity warnings and one informational record.

At 17:34 UTC the managed registry reported zero of eight workers reserved and the native prover processes had exited. The semantic workstream then received all eight CPUs for the model equations and source bridges. The original interrupted complete-audit reports, sessions and solver cache remain in their original namespace. A complete native compiler result and final Lean validation remain separate integration work.

The same independent GPT-6 Astra Max reviewer accepted the final five whole-unit packets on `ce9614e5de`. It reconciled all 56 owned source declarations and 584 successful flow/proof checks, rehashed the 25 final raw artifacts, checked the common input and tool maps, and matched each SARIF command and exit record to its ledger. Every fragment of the four formerly unresolved proof rows has valid results from CVC5, Z3 and Alt-Ergo. The reviewer identified no further focused native check for this repair. Its final evidence review ran from 17:37:10 to 17:38:42 UTC, a measured 92 seconds. Token and cost measurements were unavailable. [Round accounting](round-accounting.json)

## Complete compiler audit launch

Managed Linux run `20261128T174527-fc6100058a6b` entered the full native phase on 2026-11-28 after the five native unit checks, their independent review, the 44-candidate parity test, and both focused Lean runs passed. The equation targets checked 5,298 declarations and the source bridges checked 18,570. The semantic worktree at `7b1f690b2d` matched all 154 tracked native inputs. Preflight rehashed the private 2,671-input manifest and twelve tools. Primary at `421c73cdae` matched 148 of the tracked inputs and all twelve tools. The six differences were the two source commits delivered to the integration lead. [Launch record](20261128T174527-fc6100058a6b/launch.json) · [Source gates and retained state](20261128T174527-fc6100058a6b/prelaunch.json) · [Primary comparison at launch](20261128T174527-fc6100058a6b/primary-at-launch.json)

The canonical `--full` command selected a fresh output subdirectory named `packages-416-driver-full-20261128`. All eight workers ran on CPUs 0–7. GNATprove recorded `sessions_present=false` for that subdirectory and `cache_entries_present=true` for its ordinary complete-run solver cache. The interrupted default report namespace retained its 2,171 files, including 313 Why3 sessions, 394 generated GNAT-Why inputs and 30 unit reports. Each file was fingerprinted before launch. [Original report and session fingerprints](20261128T174527-fc6100058a6b/interrupted-default-reports-before.json.gz)

Before normal cache reuse, every one of its 30,316 files was archived, read back and independently rehashed. Its contents totalled 50,794,634 bytes. The private snapshot archive is 10,279,968 bytes with SHA-256 `51a145a951a69ca38499a1cf4ea5ffb97f342892593efca58d762cb0538000dd`. All 2,239 previously reviewed Z3 seed entries matched their original bytes. The complete audit uses the runner's ordinary full cache and regenerates the unit reports. The local archive path and digest are recorded in the prelaunch record. [Complete prelaunch cache inventory](20261128T174527-fc6100058a6b/ordinary-cache-before.json.gz)

## Complete compiler result

GNATprove proved all 21,878 checks across 81 units on private source `ce9614e5de` and exited 0. The evidence auditor rejected an arithmetic reassociation warning in the package-bindings body, and the outer command exited 1. The terminal reports contain two such locations in `Valid_Metadata`, at `silver_package_bindings.adb:69:36` and `85:49`. Complete compiler assurance remains pending. The terminal diagnosis identifies the exact source groupings, focused checks and differences from primary. [Terminal diagnosis and retained evidence](20261128T174527-fc6100058a6b/package-bindings-diagnosis.md#terminal-result-on-2026-11-28) · [Read-only monitor record](20261128T174527-fc6100058a6b/monitor-observation.md)
