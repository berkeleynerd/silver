# GPR2 discovery in the GNATprove parent

For the [indexed project](../../indexed-main-20261018/programs/argument/program.gpr)
and a fresh, faithful source walk, changing Main's length adds **zero Main
text bytes** to the GPR2 basic Ada parser. The pinned executable also fixes
the embedded knowledge base inputs. Compiler and runtime selection still
depend on the installation and effective environment. These conclusions
concern discovery only, leaving original-source identity, membership,
automatic proof and the 4 KiB policy unchanged.

## Which inputs the executable fixes

[check.py](check.py) checks the SHA-256 of the 70,178,624-byte Linux x86-64
GNATprove in [the eight traced cases from #689](../../main-capacity-689-20261220/records.json.xz).
It inspects only the elaborator `gpr2__kb__embedded___elabb` for the
following instruction sequence. After accounting for stack adjustment,
each group loads five RIP-relative addresses and transfers control to the
same map's `Include` operation (70 calls and a final tail jump). Under the
selected GNAT ABI, RDI identifies the map, RSI/RDX the key and RCX/R8 the
value. Each string has data and a pair of little-endian signed 32-bit bounds
in `.rodata`, with lower bound 1.

All **71 distinct pairs** match the shipped `libexec/spark/share/gprconfig`
files in insertion order by extension group and then name. There is one
XSD, seven ENT and 63 XML files. For this installation the comparison
removes terminal LF bytes and expands each tab to four spaces. The
[receipt](receipt.txt) gives per-value lengths and hashes, with 1,102 key
bytes and 258,504 value bytes in all. These are static instruction operands.
Interpreting them as the initialized map requires correct disassembly,
loading, elaboration, string representation and container behavior.

Source locations use [the retained GPR2 archive](../../cr-comment-gpr2-20261018/identity.json)
at [96e42838](https://github.com/AdaCore/gpr/tree/96e4283834e3c56d51f986c059770be48efaf22a).
Exact historical source correspondence remains an assumption, especially
for the [regenerated parser](../../cr-comment-gpr2-20261018/libgpr2.anod).
See `kb/tool/collect_kb.adb:74–132,203–262` and
`gpr2-containers.ads:85–88` for generation and the ordered map.

[Tree loading precedes source update](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/gnatprove/configuration.adb#L1736-L1757).
With the default base, `gpr2-project-tree.adb:899–915`,
`gpr2-options.ads:240–249` and `gpr2-kb.adb:1036–1057,1103–1113` lead to
`gpr2-kb-parsing.adb:362–406,415–487`. That code uses the embedded map
for entity resolution, parses XML in map order and retains results while
freeing readers. Validation defaults off (`gpr2-kb.ads:326–329`).
The six literal `getenv` start tags name only `PIKEOS_VERSION` and
`WIND_BASE`. A visited node can supply a constant or an empty value
and warning (`gpr2-kb-parsing.adb:780–805`). Literal counts do not
measure expansion, visits, DOM size or peak storage.

## Where selection can diverge

[GNATprove's environment setup](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/gnatprove/gnatprove.adb#L882-L934)
clears selected variables, prepends GNSA and bundled tools to PATH and
appends project search directories. [GNSA_ROOT can override the default](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/gnatprove/configuration.ads#L292-L297).
A parent's initial environment alone cannot establish the effective search.

* Executable patterns can trigger directory enumeration
  (`gpr2-kb-parsing.adb:891–924`). The iterator deduplicates normalized
  directories with symlinks resolved, then preserves a display path.
  It can skip missing or unreadable directories and ignore failed entries
  while building a set of names (`gpr2-kb-compiler_iterator.adb:107–144,316–443`).
* Candidate selection can fall back, command output contributes to
  substitutions, a spawn failure can yield only a trace, and a selected
  runtime can add knowledge base files
  (`gpr2-kb.adb:706–771,910–957,1718–1745,3537–3565`).
* Default configuration lookup, reload and reconfiguration follow
  `gpr2-tree_internal-load_autoconf.adb:386–408,588–600,702–729,801–897`.
  The resulting `autoconf.cgpr` can exist in memory
  (`gpr2-project-configuration.adb:140–195`).

Thus transfer between workspaces requires stable effective options,
environment, lookup successes **and misses**, directory contents, candidate
order, tool responses, runtime additions and configuration selection, or
separate evidence covering the variations. Embedded values alone give no
bound on candidate storage, hash collisions, simultaneous allocations or
total discovery memory.

## What varies in a fresh application source walk

Assume the same successful project interpretation, one nonrecursive
`.` source root, no prior source state, eight regular files and faithful
[OS and runtime services](../../../trusted-boundary.md#trusted-computing-base).
Allow a different common absolute directory prefix of length D, directory
entry order and representable modification times. Keep basenames and
companion contents fixed with no path aliasing.

1. The walker uses one of four initial depth slots. For each regular file it
   passes the full path and modification time. File size has no field in
   the callback record (`gpr2-project-view.adb:2865–2870,2928–2949`,
   `gpr2-view_internal.adb:560–580,594–620,654–690`).
   The eight paths total 8 × (D + 1) + 125 bytes, or 1,189 at the
   observed D = 132, with longest path 155.
2. `gpr2-build-view_tables.ads:38–61` orders file records by path only.
   A common prefix preserves the processing order regardless of insertion
   order. An empty previous set bypasses modification comparisons
   (`gpr2-build-view_tables-update_sources_list.adb:591,646–653,1142–1231`).
   Timestamps are still stored. Path lengths, hash behavior and insertion
   costs can vary.
3. The explicit file list excludes `program.gpr`. Main takes the indexed
   exception at position 1, skipping both ordinary and unindexed parser
   branches. Six other files use ordinary naming
   (same body, lines 737–811, 912–980 and 1076–1086). Later separate
   disambiguation on a copy of the sources excludes indexed units
   (`gpr2-build-view_tables.adb:809–870`). All eight #689 parent traces
   record reads of the project and six companions in the same order,
   with no recorded Main text read.
4. The [six companion snapshots](../../../../src/silver.adb#L616-L651)
   total 10,590 ASCII bytes. The basic parser can finish after a library
   header (`gpr_parser-basic_ada_parser.adb:691–806`). On the direct-read
   path the longest input's 3,358 mapped bytes overlap a 3,358-character
   result, giving 16,790 bytes of combined payload at 32 bits per character.
   This counts one decode, excluding context, tokens, other live storage
   and physical page costs. It assumes an overlay and a faithful converter
   writing at most four bytes per input byte for these ASCII companions.
   In `langkit/gen/src/gpr_parser_support-file_readers.adb:207–235,290–295,423–456`
   the byte view's upper bound is literally `4 * Buffer'Size`. For n
   eight-bit characters that names 32n byte elements over a result of
   4n bytes (see `gpr_parser_support-text.ads:23–27`). The declared view
   alone cannot establish the write bound. We observed no overrun and
   draw no conclusion about large arbitrary inputs to that decoder.

A detected tool resource failure is distinct from a silent omission.
`gpr2-build-source_base-ada_parser.adb:194–224` passes a null error logger.
An unsuccessful ordinary parse can retain filename-derived information
with `Parsed = False` (update body, lines 1065–1073). Neither this branch
nor skipped compiler candidates establish that a run lost required input
or accepted an incorrect proof. With the installation and selection fixed,
the [classic GPRbuild Main read](../../main-capacity-689-20261220/discovery/README.md#exact-conditional-arithmetic)
still has growing position and allocation requirements. In
`gpr-sinput.adb:473–506` a premature zero can install early EOF without
checking cumulative bytes against file length. Faithful complete reads
remain necessary.

## Replay

Run from this directory with the pinned installation and assertions enabled.

```sh
taskset -c 0,1 python3 -B check.py /path/to/image-tools | diff -u receipt.txt -
```

The scratch replay supplied the reference checkout as a second argument.
It passed on 2026-12-20 with Python 3.14.8 and GNU readelf and objdump 2.44
on Linux x86-64, CPU affinity 0–1. Monotonic elapsed time was 0.249 s and
child peak RSS was 86,856 KiB by `getrusage`. These measure the offline
checker only. It runs no compiler or prover.
