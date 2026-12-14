# Complete Linux compiler audit after the receipt repair

[Managed run](native-full-532.json) `20261214T155520-2461d6aa5d38` passed
on [`397e1cf5ee`](https://github.com/berkeleynerd/silver/tree/397e1cf5eee6f6b8c876713f1605822ae3e227d8).
It ran on Linux x86-64 from 15:55:30 to 16:09:41 UTC on December 14, 2026.
The managed duration was 851.354 s, including 824.918 s for the native tool.
The compiler, complete evidence auditor and shell wrapper all succeeded.

## Applicability and cache

The build and proof share all 2,726 captured input hashes. The lead checked
the live files, the 12 tool hashes and the 156 tracked native inputs. The
tracked inputs are identical at the validator revision, the integrated
implementation `8ad2d8bbf8` and documentation follow-up `8418b68bba`.
The changes to tracked native inputs since [#531](native-full-531.md)
are the catalogue, the protected receipt body and the independent Python
auditor. The remaining five differences are two generated installation
bindings, local Alire settings and two new index entries.

The host assigned six CPUs to this proof. CPU 4 ran regression and CPU 6
ran the Lean integration. The wrapper applied a 65,536 KiB soft stack.

```sh
ulimit -S -s 65536
taskset -c 0-3,5,7 python3 -u scripts/dev.py prove --full --jobs 6 --task '#532' \
  --resource-reason "host's eight-CPU allocation shared with protected receipt Lean and regression workers"
```

The audit started with no prior sessions. It used a private copy of
162,963 solver entries from `20261213T223647-e51b206cfa2b` under the
same option digest and toolchain lock. The copy excluded 135 temporary
files, all sessions and all reports. Source and destination hashes agree.
The [cache policy](cache-budget-531.md) retains `--timeout=60` and
`--memlimit=4000` with CVC5, Z3 and Alt-Ergo. The measured duration
includes reuse. Individual answer times can describe earlier computations.

## Complete evidence and comparison

All 82 units and 1,510 entities were accounted for. The full audit
discharged 2,324 flow and 20,980 proof checks. The comparison matched
those 23,304 checks and 6,818 diagnostic records to all 30,122 SARIF
entries, including severity and multiplicity. There were 35 Why3 session
files and no unproved goals. Every one of the 66,376 solver attempt
groups had a valid answer. The 35 timeout and two Z3 memory outcomes
all have successful alternatives. Signaled and interrupted attempts
supply no meaningful timing here.

The recorded answers for `silver_output_profile.adb:10499:16` and
`4344:27` remain CVC5 at 205.642 s and Alt-Ergo at 203.076 s. These
are the two single-prover results tracked under
[#373](https://github.com/berkeleynerd/silver/issues/373).
The five informational notices for caller-only analysis remain at
`silver.adb:32` and `silver_image_model.adb:24,89,117,142`. They concern
`Failure`, `Match_Byte`, `End_String`, `End_Theory` and `Structural`.
The separate automation request is
[#435](https://github.com/berkeleynerd/silver/issues/435).

The comparison checked the prior and current entity, claim, diagnostic
and obligation inventories. Only the protected receipt unit had changed
locations. After mapping unchanged source lines, no inventory difference
remained. This compares what was checked. It does not equate the meaning
of the changed instructions. The [UTF-8 probes](utf8-roots-538.md) and
[reader execution proof](receipt-review-532.md) address the behavior.

| Focused selection | Run | Flow | Proof | Comparison with the complete audit |
| --- | --- | ---: | ---: | --- |
| Protected `Read_Unit` | `20261214T152008-7514cfac7d17` | 9 | 7 | All selected checks match. The full unit has 60 flow and 179 proof checks. |
| Complete catalogue | `20261214T152734-549bec0b3055` | 6 | 27 | All eight entities and all checks match. |
| `Read_Declarations` | `20261213T140456-56a1ac929c99` | 2 | 14 | The unchanged selection matches, including the declaration postcondition. |

The last row references the earlier [focused selection](focused-repair-531.md).
Against the subprogram selections, complete unit reports add ten receipt
diagnostics and 46 output-profile diagnostics. They consist of array
initialization and operator reassociation advisories and informational
records. Neither comparison lost a selected check.

## Independent terminal review

**Accepted for Linux compiler Bronze and Silver verification.** A fresh
reviewer checked this run against `20261213T223647-e51b206cfa2b` at
`006bd7af11` and verified applicability to `8ad2d8bbf8` and `8418b68bba`.
The assignment selected GPT-6.3 Astra at Max effort. The GPT-6 family was
confirmed at runtime. The exact live variant, effort, token usage, CPU time
and cost were unavailable. The read-only inspection on CPU 2 lasted at
least 344 seconds, from 16:10:40 to 16:16:24 UTC on December 14, 2026.
The reviewer ran no builds, proofs or tests. The scope excluded Lean,
regression and the overall delivery decision.

The reviewer independently verified both full manifests and all 84 raw
reports per run, the project and import pins, six embedded runtime
texts, both sequence instances, the signed conversion and 62 vendor
declarations. The reviewer matched all 30,122 SARIF objects per run,
including locations, owners, message arguments, classification and
multiplicity. The 2,457 claims and 34,370 premise references resolved
and matched after the reader line mapping. All 470 external markers
were confined to advisories and limitations.

The reviewer rehashed all donor and destination cache entries in the
seed and checked disjoint file identities. Exactly 35 of the 1,148 work
orders changed. Their names match precisely the 35 new Why3 sessions.
All 2,060 leaf goals in those sessions had valid results, including
47 in `Read_Unit`. Neither slow site had a new session. The command and
session limits were verified without live process sampling.

All five caller-context helpers have bodies identical to the base of
the feature. Their effects claims do not imply standalone analysis.
The [#530 helpers](native-coverage-530.md) retain independent owners.
The focused reader, catalogue and declaration checks, owners and claims
all match the complete evidence. The reviewer found no blocking defect.
