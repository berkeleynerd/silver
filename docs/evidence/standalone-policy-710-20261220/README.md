# Matching the later procedure in a real application report

**[Research #710](https://github.com/berkeleynerd/silver/issues/710) · Linux x86-64 · 2026-12-20**

The existing report policy accepted three of six genuine pairs of source
and proof reports. All three rejections were above 4,096 bytes. With the
same [private reader](../native-positions-708-20261220/README.md), checking
the length of the procedure **name** in place of the length of the file
accepted all six. Raw and projected input gave the same answers.
Production still admits at most 4,096 bytes.

## What changed in the experiment

[Both builds](materialize.py) include the refined #708 reader, its 4,265-byte
fixture guard and unchanged table capacities. They differ only at the
[procedure signature overload](../../../src/silver_library_reports.adb#L1595-L1598).
Keep a one-based source and require a positive start strictly before the
exclusive end. Check that the last byte is in the source and that the
name itself fits 4,096 bytes. Both subtractions are safe after the first
two comparisons. This also avoids computing source length plus one.
For a source of at most 4,096 bytes those bounds describe the same spans
as the original predicate.

[The test](compare_policy.py) obtains the procedure and formal from the
public table, runs the real [projection](../../../tests/report_projection_probe.adb)
and invokes [Complete_Application_Proof](../../../tests/library_reports_probe.adb)
in procedures mode on both texts. The unbounded ghost model is outside
this runtime test. The probe uses the public table, with an independent
check of the positions and metadata in a second executable.

| Genuine pairs | Main bytes | Original policy | Local name check |
| --- | ---: | --- | --- |
| Base, below, edge | 284, 4,095, 4,096 | Accept | Accept |
| Indexed and default project | 4,097 each | Reject | Accept |
| Later procedure and formal | 4,265 | Reject | Accept |

The first five pairs come from the [#699 checks](../report-match-699-20261220/README.md).
Its 65,536-byte input exceeds the private guard. [The sixth](direct.py)
uses the indexed #693 project with a fresh proof, build and execution.
The original Main has SHA-256
`e16f1fc742e85a319edd208717b17f51388cf30b77fbeafc23ba6115fb8fda85`.
`Update` occupies [4098, 4104) at line 67 column 14 and `X` occupies
[4106, 4107). The report shrank from 4,460 bytes to 3,964 on projection.
GNATprove 16.1 discharged 19 flow and 48 proof checks in five reports.
The range check at line 70 column 18 has two valid CVC5 leaves.
This direct control used one worker, 4,000 MiB per prover in place of
1,000, no unrolling and no inlining. Proof took 8.885 s with a sampled
peak of 211,572 KiB, build 0.628 s and execution 0.003 s. All exited zero.

## What a match can miss

There were 22 comparisons. In addition to the six genuine pairs, the
test altered seven fields or records independently at 4,096 and 4,265
and tested two stale pairs. The original policy rejects all larger files
before it can distinguish these faults.

| Alteration | Local policy on both report forms | Independent check |
| --- | --- | --- |
| Wrong spelling or omitted entity coverage | Reject | Reject |
| Different positive declaration or check coordinate, reassigned check owner | Accept | Reject by position or ownership |
| Remove the proof row or one leaf | Accept | Reject by expected multiplicity or raw leaves |
| Use 4,095 evidence for 4,096 | Accept | Only the original byte comparison distinguishes these inputs |
| Use 4,097 evidence for 4,265 | Accept | Declaration position and original bytes both differ |

These are synthetic changes. We observed no such failure in the producer.
Preserve fresh execution, trusted complete report generation, the original
snapshot, stable workspace and every coverage check. A name match cannot
substitute for them. The extra check knows this fixture's expected proof
tree. It provides no general method of deriving all required checks.

## Experimental proof and cost

| Managed Linux run | Selected work | Flow | Proof | Selected valid Why3 leaves | Elapsed s |
| --- | --- | ---: | ---: | ---: | ---: |
| `20261220T142556-8835857c39d4` | Direct SPARK above | 19 | 48 | 2 for Update | 32.97 |
| `20261220T142712-828c231a5ea6` | Report unit lines 1595–1647 | 470 | 26 | 67 | 528.12 |
| `20261220T143506-61778346dd7c` | Raw spelling at 4078 | 1 | 3 | 11 | 17.84 |
| `20261220T143535-0da889407a94` | Raw name at 4086 | 2 | 5 | 10 | 17.49 |
| `20261220T143603-a2ee60c2c785` | Mixed name at 5898 | 1 | 20 | 62 | 36.89 |
| `20261220T143619-e06fa96d500a` | Control build | | | | 15.47 |
| `20261220T143650-3bd4c0a1089d` | Local build | | | | 14.96 |
| `20261220T143756-7aecc86d3f9c` | Comparisons | | | | 13.74 |

The region command emitted 470 flow records across the unit. Only the 26
proof checks in that region were selected. Of 290 session files, four
cover those checks. Unselected routines include unresolved goals. The
outer scheduler for further regions was retired after this run succeeded.
Selecting three subprograms directly avoided that overhead. Together the
four proof runs cover 54 targeted proof checks and 150 selected leaves.
The mixed result assumes the contracts it uses, including Mixed_Field.
This leaves the rest of the policy and its callers unproved in the private
build. No production proof or Lean correspondence changed.

In the region run, 725 vendor Big_Integer validity warnings, 14 operator
reassociation notes, 17 recursive contract and 29 numeric variant notes
were present. Each subprogram run had 12 validity, 17 recursive contract
and 29 numeric variant notes. The verifier checks warning severity and
the existing vendor validity rule even where the rule identifier is
`error`. Both builds retained the existing `defining.ads:48` index warning.
The eight managed durations sum to 677.48 s including overlap and 563.58 s
of tool time. The direct run used CPU 3, region and builds CPUs 4–7,
and the other commands CPUs 0–3. Each four-CPU command reserved four jobs.

## Replay

From the repository root, verify the [retained results](records.json.xz)
without running native tools.

```sh
p="$PWD/docs/evidence/standalone-policy-710-20261220"
python3 -B "$p/verify.py"
```

[The verifier](verify.py) reconstructs both source trees, checks declared
source inputs, the selected sessions, diagnostics and SARIF, rejects a
damaged session and recalculates the expected comparison rows. Offline
replay checks retained observations. Executables are identified by hash.
Host tools and binary outputs are outside source reconstruction.
[The collector](record.py) can reproduce the archive from the original
lab and managed run directory. The direct report paths use `$CASE`
after normalization. The direct wrapper's input list omitted two indirect
imports of measure.py, paired/runner.py and paired/inputs.py. The later
test recorded both and checked the actual direct files and reports.

For fresh experiments export R to a configured Linux checkout with matching
scripts and tools. Use an empty lab and CPUs 0–7, checking managed
reservations first. The archived runs supplied the #708 tree as the
explicit repository and ran identical scripts from a scratch copy.
The regression checkout hosted direct, region and builds. The local input
checkout hosted the subprograms and comparisons.

```sh
lab=$(mktemp -d)
bash "$p/direct.sh" "$lab/direct"
bash "$p/native.sh" "$lab/lookup" lookup
for scope in spelling raw mixed; do
  bash "$p/focused.sh" "$lab/$scope" "$scope"
done
for variant in control local; do
  bash "$p/native.sh" "$lab/$variant" "$variant"
done
bash "$p/test.sh" "$lab"
```

## Remaining work

[#712](https://github.com/berkeleynerd/silver/issues/712) follows this
original through a private driver, its snapshot checks and actual proof
settings. [#713](https://github.com/berkeleynerd/silver/issues/713)
addresses the [conditional declaration walk](../public-table-705-20261220/lean/README.md#remaining-premise)
for current admission. Other signature channels, packages, five-digit
coordinates, larger names, pooled storage and general execution costs
remain outside this experiment.

## Review

Independent review of `261d5fb790` against `ac41672f2e` cleared this
research scope. The reviewer reproduced the packet, checked 1,270
declared input hashes and 23 tool paths, matched the six pairs and all
22 rows, and checked that only the report unit object changed. The
review also inspected all 158 direct project leaves on disk, confirmed
the 150 selected policy leaves and rejected a damaged leaf in each
focused group. Of the unselected region sessions, 284 lacked overall
proof. They remain outside the claim. No blocking findings.

The lead ran the comparison and packaged results from 14:25 to 14:45
UTC with the eight managed runs above. A separate adviser recommended
the driver and admission work, now #712 and #713. GPT-6.3 Astra Max
was selected for independent proof review, about 160 s on CPU 4.
Runtime model and effort confirmation, lead and adviser settings, exact
adviser duration, tokens and billing were unavailable. The reviewer
ran no new builds or proofs.
