# Procedure effects: initial design and producer evidence

This packet supports the owner-authorized [#445 capability plan](../../procedure-runtime-effects.md).
It is initial design and discovery evidence, not a completed language delivery.
The native probes use source at `3146db733a`; the authorization/plan reached main
as `4b0510812f` through PR #481. No Oracle amendment is selected.

The [native design](native-design.md), [proof design](proof-design.md), and
[independent critical design review](independent-design-review.md) record the
accepted full-domain, lexical, invocation and fresh-event requirements. These
three subthreads selected GPT-6.2 Astra / Max. Scope/example inventory selected
GPT-6.1 Sol / High. Runtime-confirmed model/effort and token/cost telemetry are
not exposed. The designs are not implementation or proof results.

## Producer observations

All four original-source experimental GNATprove runs passed. They used eight
managed workers and inherited guest affinity 0–7, a 16 MiB stack, host-backed
temporary files, the pinned image-aware GNAT 16.1/SPARK toolchain, all-unit flow
and proof analysis and original author files. Their experimental prover switches
include `--timeout=0 --steps=100000 --memlimit=1000`; this is producer discovery,
not the canonical 60-second complete-helper policy. The production application
recipe separately uses one worker. The captured events identify full commands,
actual input/tool hashes, resource allocation and outcomes.

| Probe | Managed run | Outcome | Managed elapsed |
| --- | --- | --- | --- |
| single | `20261204T074007-47195560fd24` | success | 12.88 s |
| package | `20261204T074105-9a2504599f0c` | success | 11.46 s |
| overwrites | `20261204T074254-4552b4456625` | success | 11.42 s |
| import_only | `20261204T074800-e28bbf5188f7` | success | 11.34 s |

Each of the first two probes has 67 passed flow/proof checks including its
selected runtime units; the overwrite and import-only probes each have 66.
The [summary](producer-summary.json) separates application records from runtime
records and preserves exact signed-Integer size-12 Image translation identities.
The package report contains its own runtime calls; Main can contain only Main,
its imported Dispatch and argument acquisition. Zero-formal Quiet yields the
exact no-effect advisory, with `.ads` origin in the package case. Nested output
calls yield bare output-ghost names when visible, and lowercase qualified
`silver_io.*` names in the import-only Main case. These records motivate narrow
source-owned audit rules; they do not authorize accepting other diagnostics.

`producer/<case>/originals/` retains unchanged author files;
`producer/<case>/evidence/` retains managed events, tool/native logs, raw reports,
traces, inventory and relevant original models. `producer/runtime/` retains the
selected Silver runtime sources. Project files retain their original relative
paths; this packet is evidence, not an instruction to execute it in place.
The [retention manifest](retention.json) hashes copied bytes and identifies their
original locations. Existing gzip files remain byte-identical. The preflight
record preserves the rejected initial command which omitted the experimental
subdirectory; it launched no proof and created no managed run.

## Capacity and focused arithmetic

The [proposed retained-report account](../../procedure-runtime-effects-report-capacity.md)
extends the previous package envelope for shorter 29-byte procedure declarations,
transitive runtime globals, no-effect messages, package Image and original-unit
filenames. Its proposed maximum is 264,041,915 bytes, leaving 4,393,541 bytes in
the current 256 MiB allocation. It bounds each retained report, not solver input,
call trace length, stack or peak process memory. Independent final review and
actual native/proof integration remain pending.

Managed run `20261204T080522-5a8f132d5db1` passed the three selected arithmetic and
schema tests in `tests/test_capacity.py`. It deliberately reserved one worker for
serial Python arithmetic in the isolated documentation worktree; affinity is
recorded in its events. No compiler or prover ran. The tests independently
maximize the source products and check retained-record serializer allowances.
The initial [capacity design](capacity-design.md) and [computed values](capacity.json)
remain preserved as review inputs.

## Warm-cache provenance

`cache-seed.json.gz` contains the 60,600-file verified transfer inventory for the
independent proof worktree. The entire warm `.silver/linux-x86_64/proof` tree,
including Lake metadata and private/server objects, and the pinned Lean install
were copied with preserved metadata into separate paths. Source and destination
SHA-256 hashes match. The seed originates in `tmp/named-array-parameters-410`,
whose last complete accepted Lean audit was `20261204T000127-b21bb6ba0e1c`.
The copy was made at planning main `4b0510812f`, which changes no governed inputs
from that delivery. This is cache provenance; subsequent focused runners must
synchronize their current sources, invalidate dependencies and freshly audit
actual scope. It is not a new complete or kernel-replay result.
