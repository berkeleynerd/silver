# Repaired package Imports and complete Lean provenance

The complete Linux x86_64 check passed on 2026-11-30. Lean 4.34.1 freshly
audited **1,686 project modules and 220,190 declarations**. Its foundation
inventory was `propext`, `Classical.choice` and `Quot.sound`. The exact audited
module set equals both the tracked project's and the generated workspace's
module sets. The original-source assurance, authoritative source certificates,
closed `modelImports` witness and `model_imports_nonempty` theorem are included.
The source pipeline's tool-contract premises still apply.

| Managed run | Scope | Fresh builds | Modules / declarations | Build / fresh audit | Managed / outer duration | Outer exit |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `20261130T051337-c616b8fc3f4e` | Four focused source and Imports endpoints | 2 | 1,506 / 204,918 | 8.813 / 7.123 s | 27.214 / 30.960 s | 0 |
| `20261130T051903-4326b88c55a2` | Complete `Silver.Audit` with `--provenance` | 6 | 1,686 / 220,190 | 13.608 / 7.110 s | 39.053 / 42.877 s | 0 |

## Source repair and cache reuse

The first four-target attempt ended with outer exit 1. Four proof references in
`ApplicationPackageModelImportsLibraries` failed to resolve in exported terms.
Its log records 242 successful sibling builds. Before the retry, 1,504 of the
1,506 required modules had compiled objects and matching Lake trace markers.
Each of those objects, traces and markers still matched the captured inventory
after the complete audit. [Failed source run](../lean-source-failed/README.md)

The reviewed patch puts the four private proof references in `by exact` blocks.
The retry's captured proof delta from `4832249801` equals the committed diff
to `67836dbd1a`. The resulting library file has SHA-256
`ea8339cf7d5abb26d0054bc52d0f74dd21592c9d36026583d3ddca9e9e6d1ddb`.
Lake rebuilt the two missing modules, `ApplicationPackageModelImportsLibraries`
and `ApplicationPackageModelImports`. The remaining requested endpoints
were `PredicateCorrespondence`, `PredicateExamples` and `SourceCertificates`.
The feature branch carries the checked proof at `7b1bcce6df`.
[Focused launch, source delta, surviving objects, logs and fresh audit](source-retry.tar.gz)

All 1,686 complete-project modules had an object with its matching trace marker
before complete validation. Comparison with the prior complete workspace identified
six potentially affected modules outside the focused union. Lake rebuilt all six,
including `ApplicationPackageBasicChecking`, `ApplicationPackageRoutineFrameBinding`,
`ProcedureMetadataSourceBridge`, `Source`, `Silver` and `Silver.Audit`. The
runner then invoked the audit separately with the complete root. Both runs used
the warm workspace and ordinary kernel checking. Clean rebuild and independent
`leanchecker` replay were disabled. [Complete preflight, commands, logs and provenance](complete-provenance.tar.gz)

## Inputs, resources and readback

The terminal check re-enumerated all 1,796 governed source and configuration
inputs and matched their SHA-256 values to the two managed captures, the live
inputs, validator commit `67836dbd1a` and primary implementation `7b1bcce6df`.
It also rehashed the two pinned tool executables, all 1,688 workspace inputs and
all 10,108 compiled files enumerated by the runner's `*.olean*` policy. The
workspace's `src` link resolved to the validator's authoritative Ada source
directory. The complete outer exit was recorded at 05:19:45 UTC. At 05:21:10
UTC the host had zero active managed runs, zero reserved workers and zero
Lean or Lake processes. [Terminal verification](verification.json)

Both runs used automatic eight Lake workers and eight Lean threads per process
on CPUs 0–7. The per-process Lean memory setting was 16,384 MiB, and soft and
hard OS stack limits were 16 MiB. The four focused resource samples and five
complete samples record observed RSS and host availability. The outer drivers
recorded maximum child RSS separately at 2,629,488 KiB and 2,729,952 KiB.
[Archive member hashes and original file locations](artifact-manifest.json)

The selected proof diagnosis and validation setting was GPT-6.2 Astra / Max.
Live model/effort and token/cost totals were unavailable. The table reports
tool execution time. CLI memory was not updated.
