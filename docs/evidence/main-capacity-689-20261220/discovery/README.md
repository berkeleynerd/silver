# Project discovery for indexed Main

At [the selected Silver revision](../../../../src/silver.adb#L242-L292),
one **application** file still selects seven Ada files. The output branch
writes and checks [the six companion snapshots](../../../../src/silver.adb#L616-L651)
even with no I/O call. Its [541-byte project](../../indexed-main-20261018/programs/argument/program.gpr)
matches the observed base project and [R92's input](https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/evidence/retained-fixed-report-composition-20261024/gpr-baseline/inputs/program.gpr)
byte for byte. Only Main has indexed naming. Keep the immutable original,
each library, project and selected configuration bound to the same run.
The calculations below concern external tools on hypothetical larger
inputs too. They leave admission, uniform automatic proof and the
4,096-byte policy unchanged.

## What can be held fixed

GNATprove [loads its tree before updating sources](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/gnatprove/configuration.adb#L1736-L1757).
In [GPR2 96e42838](../../cr-comment-gpr2-20261018/identity.json),
`gpr2-build-view_tables-update_sources_list.adb:768–811,912–980,1076–1086`
copies the indexed Main unit and skips its basic Ada parser. The six
default-named companions take the naming-convention path. The observed
edge parent checks Main metadata, opens those six and has no Main text
open. The [earlier indexed argument](https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/research/retained-producer-parent.md#gpr2s-indexed-main-read-projection)
transfers to that Main discovery branch. It gives no bound for the
companion parser or later frontend reads.

For a **fixed successful discovery context**, hold the effective tools,
options, environment, search paths, directory entries, timestamps as
consumed, config selection, companion bytes and host services fixed.
Assume the same control flow and allocations under permitted path and
metadata substitutions. Then neither changing the body nor adding legal
leading whitespace adds Main text work to this GPR2 branch. Likewise
classic project syntax and configuration generation precede its first
Main text scan. One can carry the fixed costs as a parameter, including
live storage while a child runs. Fixed RSS on its own cannot certify
available headroom for the variable work.

The first missing **discovery** implication for an actual class of fresh
runs is that these inputs and substitutions really have that effect.
Even at 284 bytes, equal project text leaves generated filenames, hash
keys, PID widths and search results to account for. In GPR2, with no
configuration override, `gpr2-project-tree.adb:899–915` passes
`Options.Base` (`gpr2-options.ads:240–249`). This takes the default
knowledge base through `gpr2-kb.adb:1036–1057,1103–1113` and
`gpr2-kb-parsing.adb:362–406,415–487`. It processes **embedded** XML and
entities, retaining parsed results as readers are freed. The [build recipe](../../cr-comment-gpr2-20261018/libgpr2.anod)
supplies a separate database input. The generator
`kb/tool/collect_kb.adb:74–132,203–262` joins lines with LF and expands
tabs. Even an inventory of classic Gprconfig file opens cannot establish
this map. Then `gpr2-tree_internal-load_autoconf.adb:386–408,588–600,702–729,801–897`
checks default configuration, reloads the project and can reconfigure.
`gpr2-kb.adb:910–957` selects compilers and runtime additions.
`gpr2-project-configuration.adb:140–195` can parse an in-memory
`autoconf.cgpr`.

A focused next check would fix the base installation and vary only
fresh directory suffixes and temporary path lengths. Bind the embedded
map (or establish it as an invariant of the selected executable),
effective target, selected compiler/runtime, fallback and generated
configuration contents. Check lookup failures as well as successful
opens. Prove that the allowed substitutions preserve branch and
allocation bounds or give a bound for each variant. A changed database,
path alias, compiler candidate, pre-existing config, source-info file,
incremental directory or retry path invalidates that transfer. Under a
hypothesis fixing **all** of this, the variable part below still requires
a physical allocation and full-read argument.

## Which classic buffers coexist

Use [GPRbuild bdfb879c](https://github.com/AdaCore/gprbuild/tree/bdfb879cf03643ec8e48a09ce07b08c4a6ff0263/gpr/src)
and the [six-file comparison](../../segmented-positions-20261220/trace/pins.json)
under the same relevant-behavior premise. The native Alire 26.0.1
manifest names release `gprbuild-26.0.0-1`. Its executable SHA-256 starts
`aff9fde5ca76`. The GNATprove 16.1.0 bundled executable starts
`cd133732f579`. Neither the trace nor version strings establish full
source correspondence.

* Each [proof child](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/gnatprove/gnatprove.adb#L205-L217)
  supplies a target. With no project imports, one user project and
  one generated configuration precede Main. See
  `gpr-conf.adb:1668–1699,1803–1828,1876–1903,1991–2011,2496–2522`
  and `gpr-part.adb:1516`.
* Native Silver supplies no target. For the observed successful
  fallback, `gpr-conf.adb:1803–1815,1991–1994,2017–2088` sets
  `Config_Try_Again`, restores flags and reparses. The first pass
  checks configuration only (`gpr-nmsc.adb:9418–9444`). The second
  hits the existing project path but reads a **different configuration
  path**, even at equal length. Both remain live. `GPR.Initialize`
  and `Reset` (`gpr.adb:1236–1270,1651–1705`) reset project data.
  The retained tree has no caller of `Source_File_Trim`, and the
  two clears in `gpr-util.adb:153–232` are checksum paths outside
  this prefix.
* The [indexed subunit test](../../segmented-positions-20261220/trace/README.md#gprbuild-can-stop-first)
  reads Main at `gpr-nmsc.adb:8010`. The same display path at
  `:8983` or `gpr-util.adb:2366` reuses its buffer through
  `gpr-sinput.adb:421–447`. The two ordinary companion bodies have
  specs, so the other-part tests at `:8975–8985` in Nmsc and
  `:2346–2354` in Util avoid subunit reads. This counts discovery
  only. Child compiler naming pragmas, runtime files, ALIs and
  potential later checksum scans have their own accounting.

[R92](https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/evidence/retained-providers-auxiliaries-round92-20261024/README.md#L55-L71)
prices particular parsed tables for explicit targets and prospective
runtime clauses. Its three pre-addition inputs have 6,809, 7,019 and
7,083 bytes. The actual edge configurations below differ. Neither
those table totals nor the older [single-configuration native example](https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/research/retained-gpr-parent.md#exact-selected-execution)
establishes this native retry's costs.

## Exact conditional arithmetic

Let A = 4096, M = 2³¹−1 and q(n) = A × (floor(n/A) + 1).
For each new successfully read path, start L is the sum of prior live
extents q. The first starts at zero. Assume regular immutable files,
accurate length, full reads and signed 32-bit operations
(`gpr.ads:71,95,111–117`, `gpr-osint.ads:40–88`). In `gpr-sinput.adb`:

1. Line 473 converts n to Integer, requiring n ≤ M.
2. Line 478 requires L + n ≤ M for EOF. Aligning the next file at
   lines 450–455 computes the previous EOF **plus A** before division.
3. Lines 645–658 always advance SP by A after the last index write,
   even for the last file. Thus L + q(n) ≤ M, equivalently L + n ≤
   M − A. At EOF 2,147,479,552 the index 524,287 fits the declared
   array (`gpr-sinput.ads:93–94`), but the final SP becomes 2³¹.
   These are mathematical representation tests. They predict no
   particular unchecked-machine failure.

| Separate GPRbuild process | Edge configuration bytes by opened descriptor | L | Last n satisfying these position tests |
| --- | ---: | ---: | ---: |
| Data representation | 7,060 | 12,288 | 2,147,467,263 |
| Globals | 7,320 | 12,288 | 2,147,467,263 |
| Translation | 7,384 | 12,288 | 2,147,467,263 |
| Native | 7,098 + 7,098 | 20,480 | 2,147,459,071 |

These starts are derived, conditional on the above path lifetimes.
Each configuration in [4096,8191] contributes two blocks. Another
byte at 8191 costs another block. For Main the step from 4095 to
4096 doubles its extent even at fixed work.

The three or four file records fit the initial ten
(`gpr-sinput.ads:302–307`). Each physical array needs n+1 characters,
plus separate map, record and line storage. The shared index reserves
524,289 entries. For [this family](../family.py) with k steps, padding
is n − (227 + 57k) bytes. One LF per 64 padding bytes precedes
`with Silver_IO;` and its LF. The scanner stops at `procedure`
(`gpr-scans.ads:125–150`, `gpr-sinput.adb:694–724`), giving
floor(padding/64) + 2 line starts. Repeated scans append only new
positions (`gpr-err-scanner.adb:2375–2383`). Capacity starts at 500
and doubles before freeing the old table (`gpr-sinput.adb:47,85–100`).
At the position extremes above it reaches 65,536,000 entries.
At four bytes each the last growth overlaps **393,216,000 bytes** of
old and new line payload while the Main buffer is live. That growth
occurs earlier than scan completion. Metadata, alignment, allocator
costs and other live processes remain additional. Assume successful
allocation, valid virtual-origin addressing and faithful reads.
Lines 499–506 request the original length on every read and exit on
nonpositive counts. A premature zero can install EOF early. File size
alone does not imply source identity.

Run `python3 -B check.py` here. This offline check uses integer controls
at the boundaries and small family inputs. It runs no compiler or prover.
Linux x86_64, CPU affinity 0–1, Python 3.14.8, 2026-12-20.
The scratch replay against the packet directory passed in 0.953 s
with 17,272 KiB child peak RSS (Python monotonic clock and
`getrusage`). The measurements concern the arithmetic script only.
