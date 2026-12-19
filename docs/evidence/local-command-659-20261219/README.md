# Two rooms, with scripted and live commands

[Assessment](../../research/local-command.md) · [#659](https://github.com/berkeleynerd/silver/issues/659) · [Measurements and hashes](results.json) · Linux x86-64, 2026-12-19

Both Silver scripts and both isolated Ada/SPARK programs proved and
built. All 47 execution cases matched the specified observations.
Two of those cases reproduce an EOF limitation in the experimental
reader. Only the scripts are Silver applications.

## What the reader does

The [specification](console.ads) and [body](console.adb) are a research
fixture for one Linux LP64 process using descriptor 0 exclusively.
The imported libc `read` takes a pointer to an unsigned byte and a
count of one. It may block. The binding relies on the GNAT C convention,
Linux types, descriptor stability and the documented behavior of libc.
A zero result means EOF. A return other than zero or one ends the read
with an error, including interruption or temporary unavailability.
There is no retry, hidden read-ahead or unbounded drain.

| Status | Observation in at most 64 attempts | This Main |
| --- | --- | --- |
| 0 | LF after 0–16 bytes | Compare exact length and bytes |
| 1 | LF or EOF after 17–63 bytes | Print `Too long` and try again if turns remain |
| 2 | EOF before any byte | Stop silently |
| 3 | Read error even after a prefix | Print `Read error` and stop |
| 4 | 64 bytes without LF | Print `Input limit` and stop |
| 5 | EOF after 1–16 bytes | Print `Incomplete` and stop |

The proved postcondition bounds status and count, guarantees space padding
and makes every nonzero result empty. It gives no proof that a particular
sequence was read or that Main implements the intended game. Status 0
carries raw bytes. A CR, NUL, high byte or trailing space changes the
command. The game prints only literal replies. The
[proposed Silver contract](../../research/local-command.md#proposed-next-capability)
would need a printable input policy and persistent terminal state.

[Execution tests](play.py) cover 22 live two-room cases, 21 live key
cases and two cases per script, the matching transcript and a failed
write. The live tests include the following observations.

- Each command in a single pipe write gets its own reply. In the
  alternating test the next command waits for the previous reply.
  Multiple writes can coalesce. The reader requests one byte at a time.
- An overlong line cannot move the player or take the key in these tests.
  With 63 payload bytes the next LF fits the read budget. With 64 bytes
  Main stops even if `look` immediately follows. Only Main enforces
  this stop. A fresh call to the adapter could consume a suffix.
- With a canonical pseudo-terminal, send 17 bytes, then VEOF twice.
  The first VEOF releases the partial line and the second gives a zero
  read. Both games print `Too long` and can answer a later `look`.
  With an exhausted pipe the next read instead sees EOF again.
- Reading a directory or a nonblocking pipe exhausted after `look`
  reports a read error. With healthy output the process still exits
  zero. Writing to `/dev/full` sets exit status one on all four binaries.
  A console message cannot stand in for an agreed failure exit policy.

## Measurements

| Program | Main bytes | Flow | Proof | Why3 goals | .spark bytes | Largest order bytes | Seconds | Tree MiB | gnatwhy3 MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [Rooms script](rooms.adb) | 1,952 | 19 | 50 | 185 | 93,526 | 680,579 | 9.542 | 499.2 | 113.9 |
| Rooms live | 1,563 | 17 | 52 | 183 | 88,237 | 605,435 | 7.922 | 207.5 | 113.4 |
| [Key script](key.adb) | 3,258 | 19 | 53 | 205 | 98,212 | 1,097,111 | 9.764 | 499.4 | 113.1 |
| Key live | 2,530 | 17 | 55 | 203 | 92,923 | 904,810 | 8.496 | 205.6 | 115.3 |

Each row is one fresh observation in the order shown. Script time and
memory cover `silver compile`, including proof and build. The observed
GNATprove spans within those commands were about 8.26 and 8.70 seconds.
Live time and memory cover GNATprove alone. The live build used
[probe.gpr](probe.gpr) separately. Tree is the sampled sum of RSS for
the command and descendants. Shared pages can count more than once.
The last column is the sampled maximum for one `gnatwhy3` process.
Sampling every roughly 25 ms can miss short peaks. The largest work
order was Main in all four cases. The scripts load the argument library.
The probes load Console instead. These figures do not quantify a speedup.

All used GNATprove FSF 16.1.0, one worker, all units, all flow and
proof checks, level 2, 100,000 steps and no loop unrolling. The
[production application command](../../../src/silver.adb#L262-L277)
sets 1,000 MiB per prover. The independent probes used 4,000 MiB
and disabled inlining. The [measurement driver](measure.py) checked
available memory and disk before each measured command. No resource
guard tripped. Available memory stayed above 60 GiB at sampled points. The
eight-CPU host allocation was respected. Each job inherited a single
guest CPU. No capacity or policy settings changed.

[Report and execution checks](review.py) compare original bytes,
generated workspaces, project and runtime inputs, recorded hashes,
unit inventories, completed jobs, flow and proof counts, and proved
goal nodes in Why3 sessions. The existing [Silver auditor](../../../scripts/check_evidence.py)
checked all five units in each script job. The separate four-unit
probe checks distinguish imported bodies from owned code. The only
flow advisories were overwritten initializers for Status in the scripts
and Line, N and Status in the probes. The counts exclude these warnings.
The controls also ran `silver check` on each live Main, the proposed
read under the Silver context, and the same source with that call
replaced by `null;`. Only the last of those three was accepted.

## Provenance and replay

The source base was [4b22a4ea5c](https://github.com/berkeleynerd/silver/commit/4b22a4ea5c994380d4992c7051133bc2b0f01a66).
The existing compiler came from [225b10334b](https://github.com/berkeleynerd/silver/commit/225b10334be832597c8603ca6a8d547a2bd0c88c).
The compiler sources, scripts, proofs, catalogue, project and Alire
manifest matched across those revisions. The first study commit
[a5b89692d3](https://github.com/berkeleynerd/silver/commit/a5b89692d3ee61cd7d1478346c910927b2693aa9)
contains all measured sources. Later tests use the same four products.
No compiler-wide proof, Lean audit, hosted CI or macOS run was repeated.

| Managed run | Result |
| --- | --- |
| `20261219T195747-6a1c835ace82` | Both scripts accepted |
| `20261219T195826-83c45210519f` | Focused reader, 5 flow and 12 proof checks including its complete postcondition |
| `20261219T195940-ca49d6c0eb15` | Four fresh proof and build jobs |
| `20261219T200227-151eb3b54667` | Report comparison and 43 executions |
| `20261219T200442-f08bec5e67c8` | Same captures and 47 executions after review |

To repeat in a bootstrapped Linux checkout with a built compiler,
inspect `python3 -B scripts/dev.py paths` and `python3 -B scripts/dev.py runs status`.
Choose one free guest CPU in the allocated mask and set `CPU` to its
number. Run from the checkout root with at least 24 GiB available memory
and 4 GiB free on both the work filesystem and /tmp. Use a fresh output
directory. The review writes a new results file and two pairs of controls.

```sh
set -eu
ulimit -s 65536
root=$PWD
e=$root/docs/evidence/local-command-659-20261219
tools=$root/.silver/linux-x86_64
out=$(mktemp -d)
mkdir "$out/run" "$out/check"
study_tool() {
    taskset -c "${CPU:?choose a free guest CPU}" python3 -B scripts/dev.py tool \
        --task '#659' --jobs 1 --input "$e" \
        --input "$tools/compiler/bin/silver" --input "$tools/image-tools/bin/gnatprove" \
        --input "$root/src/silver_io.ads" --input "$root/src/silver_io.adb" \
        --input "$root/src/silver_output_libc.ads" "$@"
}
study_tool --workspace "$out/run" -- python3 -B "$e/measure.py" "$root" "$out/run" \
    rooms-script rooms-live key-script key-live
study_tool --workspace "$out/check" --input "$out/run" --input "$root/scripts/check_evidence.py" \
    -- python3 -B "$e/review.py" "$root" "$out/run" "$out/check"
cat "$out/check/results.json"
```

The report checks require the local workspaces, including the fresh
compiler-created program directories. Replays can differ in timings,
paths and generated hashes. To play the isolated example after replay,
run `"$out/run/key-live/bin/main"` and try `inventory`, `take key`,
`unlock`, `go north`, `look`. Each command needs a newline.

## Review and effort

| Work | Selection and result |
| --- | --- |
| Lead | GPT-6, serving variant and effort unavailable. Integrated sources and measurements. Corrected a draft checker that treated references to other units as locally defined entities. No proof rerun needed. |
| Capacity | GPT-6.3 Astra Extra High, static review of source limits and Lean dependencies on CPU 7, about two minutes. |
| Reader | GPT-6.3 Astra Max, isolated protocol and SPARK contract design on CPU 7, about one minute. The lead checked and proved the fixture. |
| Independent review | GPT-6.3 Astra Max, about one minute on CPU 7. Checked `a5b89692d3`, matched 60 hashes and 776 proved Why3 goals, replayed 43 executions and checked 20 additional suffix cases. No blocker for research. |

The reviewer identified the overlong EOF distinction and suggested a
direct suffix test at the cap. The lead reproduced both on both binaries,
adding four cases to the retained suite. The result informs
[#661](https://github.com/berkeleynerd/silver/issues/661). The same reviewer checked the
[additional cases and assessment](https://github.com/berkeleynerd/silver/commit/7019a7388a5c2775cee7ce7e6e27ad7a69ef34c1)
in about 20 seconds, reproduced the four observations and requested
clarification that no resource guard tripped. The final edits clarify
that point and the repeated use of one procedure.
Agent efforts are selected settings. Runtime confirmation, token counts
and incremental costs were unavailable. Agent work and native times
overlap. No inference about relative model performance follows.
