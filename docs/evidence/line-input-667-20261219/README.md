# Local input validation

[Capability](../../local-input.md) · [Assurance](../../assurance.md#sequential-local-input) · [Work order](https://github.com/berkeleynerd/silver/issues/661)

The [integrated revision](https://github.com/berkeleynerd/silver/commit/ac4519e3a9b4ce0ff5cd8ac0e5de5dfe692d4ba5)
passed the [complete Linux audits](#complete-linux-audits) and
[regression](#regression-on-linux-x86-64). The
[independent review](#independent-disposition) found no open blocker.

## Play and boundaries

The [payload comparison](../local-input-663-20261219/README.md)
precedes the final child package. Runs `20261219T202513-63f8b4ceb2e2`,
`20261219T202924-4bd53085a08d` and `20261219T203331-d96b764bb714`
proved 21 original Ada/SPARK programs against the reader. The first
attempt lacked the image adapter. Building it resolved the setup failure.
Run `20261219T202845-dd2379960664` exercised 41 boundary cases,
including EOF with queued input, a nonblocking read error and an output
failure. The native report harness exercised 411 checks in
`20261219T203735-a408ec6a2121`.

Run `20261219T203954-e556eb9c1d25` used the Silver compiler on the
[game](../../../samples/lantern_tower.adb), repeated calls, a read inside
eliminated control flow and 77 reads. Run `20261219T205132-b97ab70e6b57`
played the game [one command at a time](interactive.txt). Two earlier
harness attempts used the toolchain working directory for project
imports. The [driver](play.py) locates the checkout from the absolute
application workspace path. It compares the original Main, audits the
selected evidence, checks manifest cases and waits for each expected
reply before writing the next command.

Run `20261219T210730-d97e278400a1` compiled and audited eleven 4,096-byte
originals, including deep nesting, a 245-atom guard, 155 prefix slices,
long identifiers, tabs, empty loops, swapped integer destinations and
names shared with runtime entities. See the
[capacity account](../../local-input.md#report-capacity).

## Review and repairs

- Review of the catalogue and auditor found missing composition and
  runtime entries, stale fixture counts and an ambiguity between
  buffer prefixes and selected operations. The live catalogue and
  checked-in JSON now agree on the nine runtime files. The auditor
  checks the original Main flow status and distinguishes a prefix
  slice from the selector of a call.
- The first Lean argument admitted an independently chosen publication
  response and canonical reports. The revised delivery proof uses the
  generated inventory, printed rows, claims, snapshots and artifact
  of the same invocation. Independent reinspection at `d2a331d3f9`
  found this resolved, subject to the documented tool premises.
- The first whole-unit report proof `20261219T203809-d314cef91e97`
  was interrupted while the solver expanded both projections inside
  the caller. The caller now uses the proved mixed-report equality.
  Two local body-hiding annotations keep the classifiers abstract
  there. Run `20261219T212334-5a8f99543512` checked all eight duties
  of that helper. The full report classifier and its raw counterpart
  remain subject to proof.
- On the rebuilt compiler, `20261219T213341-1abf7ad001b4` reproduced
  the game transcript. One of eight further originals exposed a Python
  audit error. GNAT counts LF followed by CR as two line breaks and
  CR followed by LF as one. The audit had collapsed both. The corrected
  checker reexamined all nine original applications, checked all seven
  reports for each and ran the executables in
  `20261219T213611-5f9765cddaf7`. The regression now rejects a changed
  source with stale call positions even when the token sequence agrees.
- Independent inspection at `9df884ebc1` found that a declaration
  moved to a different file section in both GNAT cross-reference
  files could still satisfy the global call check. A mutation moved
  `Read_Line` under `silver_io.ads` for both the game and a 77-read
  program. Both survived the old audit. At `1d65db6c95` the auditor
  requires each section number to resolve to the named dependency
  and checks declarations and calls in their own files in both phases.
  It rejected both mutations and accepted the 24 unaltered applications.
  This checks consistency under the GNAT producer assumption. It cannot
  authenticate arbitrary fabricated tool output.
- In the next whole-unit proof, `20261219T212658-b824ad39e574`, all
  three provers timed out at subgoal 12 of `Complete_Application_Proof`
  and subgoal 155 of `Mixed_Map_From`. The former needs the policy
  established by each `Audit_Report` call. The latter needs the per-member
  equality established by `Mixed_Map_Name`. The callers now use these
  postconditions directly. The audit permits the two additional
  expression-body targets only in the reviewed report body. The
  mutation tests include other filenames, unrelated targets and
  check-suppressing annotations. The executable expressions, contracts
  and solver policy are unchanged.
- At `5de93c2965` the whole-helper checks passed. Run
  `20261220T000759-31ed0f8715e0` proved termination, global dependencies
  and the postcondition for `Complete_Application_Proof`. Run
  `20261220T000917-519754e3d76a` proved all 29 checks on
  `Mixed_Map_From`, including the recursive variant and postcondition.
  The two policy renderings cover the same 42 copied spans, including
  the new endpoints 466,163 and 482,167. Both the native scanner policies
  and their source bindings remain in scope.

## Intermediate integration at `5de93c2965`

The compiler built on Linux x86-64 in `20261220T001950-a30c2c1c33cc`
at `5de93c2965`. The interactive run `20261220T002018-63c71889aae4`
recompiled the 3,587-byte original and checked 21 entities in seven
reports, with 27 flow and 72 proof checks. The replies and exit statuses
matched [the recorded session](interactive.txt), including the 24-turn
limit and a nonblocking error after a partial line.

The focused Lean check `20261220T001625-d15213b00338` rechecked all 67
changed modules in an import closure of 2,945 modules and freshly audited
293,354 declarations. It used one worker and one Lean thread while the
other seven CPUs were assigned. Its 3,305 inputs include the source
trees and scripts. The two changed import facades were explicit targets.

### Final report repair

The same failed unit also left the object equality in
`Audit_Normalized_Report` open at line 7715. The three failures are
kept as failures. In `20261220T003057-a694c899acfa` hiding the
`List_Spec` body still left the quantified function case unproved.
A ghost loop for function witnesses passed 24 checks in
`20261220T004030-ffa576db2cc0`. Its caller then left the analogous
worker count open in `20261220T004230-e1401089b23f`.

The [final implementation](../../../src/silver_library_reports.adb)
uses the exact result of `List_OK` for each element of a prefix.
The three ghost helpers lift it to a whole range, including empty
ranges. The indexed helper handles both functions and worker ceilings.
The initialization helper preserves the required-output guard. The reader
helper compares the flow and proof ranges directly. All three prove
both sides of the quantified equality. All preconditions, assertions,
loop initialization and preservation checks and postconditions passed.

| Whole helper | Run | Flow | Proof |
| --- | --- | ---: | ---: |
| `Indexed_Witnesses_Agree` | `20261220T005255-361ced08b09b` | 1 | 23 |
| `Initialization_Witnesses_Agree` | `20261220T005451-53fc6b1b1c57` | 1 | 25 |
| `Reader_Witnesses_Agree` | `20261220T005652-2ac6d1efb10b` | 1 | 15 |
| `Audit_Normalized_Report` | `20261220T005824-8ef6a4bfc72e` | 7 | 86 |

These runs used five workers on the native report tree. The body of
`644a062733` is byte-identical to that of the integrated
`ac4519e3a9`. The two Lean renderings now end at byte 487,899.
The assertion at 7830 and the caller postcondition at 7720 both passed.

## Validation of the integrated revision

On Linux x86-64 the [game](../../../samples/lantern_tower.adb) was
rebuilt and played from the final implementation `ac4519e3a9`.
The native build `20261220T010247-da2a285987de` and the interactive
run `20261220T010640-a0a4ef25f011` used one CPU and a 65,536 KiB stack.
The Main bytes, seven reports, 27 flow checks, 72 proof checks and
transcript matched. The game checks lock state, pickup, inventory,
invalid input, backtracking and exit behavior. These runs exercise
particular programs. The [assurance account](../../assurance.md#sequential-local-input)
states the general claim and premises.

### Regression on Linux x86-64

| Revision | Build | Managed test run | Methods | Test seconds |
| --- | --- | --- | ---: | ---: |
| `9df884ebc1` | `20261219T213651-ca11c0326f6b` | `20261219T213956-111daf0e064c` | 1,150 unfiltered | 13,475.896 |
| `ac4519e3a9` | `20261220T012516-0937a51a3bdc` | `20261220T012556-56a6fb08ca00` | 240 affected | 1,294.729 |

Both test processes used two CPUs and a 65,536 KiB stack. Both
finished with unqualified `OK`. The original inventory includes the
maximum dynamic expression and both sample groups. The 107 manifest
entries include the adventure. The [method inventory](regression.json)
lists 911 retained and 240 fresh results, disjoint and covering all
1,151 methods, including inherited methods. The rerun replaces 239
prior results and adds the new ALI mutation test. The final inspection
matched each method once in its selected run and checked the build
and suite journals, terminal records, input hashes and artifacts.

The two suites captured the same 3,595 input paths. The differences
were the rebuilt compiler, the report body and its Lean reconstruction,
the Python evidence checker and the evidence and line input test files.
All 12 tool identities matched. Fresh tests include the entire evidence
module, line reader, nonprotected manifest, native report and projection
fixtures, platform isolation, output and tool-failure checks and source
scans. The extra Lean source ranges do not enter the other four tested
import closures. Tests using synthetic projects retain their own
auditors. An initial selection omitted 132 affected fixture cases.
The independent review added them before the rerun.

We compared both builds in the same installation. The [ELF comparison](elf.json)
found 12 changed source line arguments to the same GNAT exception
handlers, two precondition message locations and four GNAT binder
version bytes for `silver_library_reportsB`. The reviewer found no
instruction or dynamic relocation referencing that version. All other
loaded code and data matched. The image adapter was identical. Neither
file had a build ID, so a preliminary comparison script that expected
one stopped. The corrected comparison checked the absence of both
notes and matched every other difference to the shifted source lines
and binder. None of the 911 retained tests relies on those diagnostics.
The native and Lean proof audits are separate from this test reuse.

### Focused proof coverage

The reader covers the complete `Read_Line` contract. The C binding
has an imported specification. The profile includes the bounded scanner
and all 30 analyzed entities. The library check covers capture, proof
selection and readback. The report table, application metadata, shared
projection caller, catalogue and compiler driver checks cover the new
dependencies through publication. The unchanged `Failure` procedure
in the driver is analyzed at its calls. Its body at lines 37–42 is the
same as lines 35–40 of `ee9797af91`. We make no standalone contract
claim for this helper.

The early reader and scanner runs preceded the new generated runtime
table. Neither imports it. The library and driver checks used the
updated table. The generated build and image settings agree after
substituting installation roots. The Alire settings differ in the
index update time. We compared the locked toolchain, unit sources,
changed dependencies and proof settings separately. The integrated
proof used the actual generated directory strings in the compiler
installation. The focused solver workspace is separate from the full
compiler cache.

The final focused Lean run `20261220T010331-19e4f9d63c36` checked
3,305 inputs against the integrated tree, including all changed Ada
sources and scripts. It built the changed import closure with both
public import modules selected and audited 293,354 declarations
across 2,945 modules, including the 67 changed modules. Its targets
included local input, static tasks, scalar workers and periodic tasks.

The [native inventory](native.json) records the ten complete unit
checks, their solver settings, input differences, entity modes and
evidence hashes. The reader binding exposes an imported operation. Its zero
checks reflect the external implementation boundary.

| Focused unit | Run | Flow | Proof |
| --- | --- | ---: | ---: |
| `silver_io-input` | `20261219T202234-0eab2f2561b7` | 8 | 17 |
| `silver_libraries` | `20261219T202516-f969d21b588b` | 46 | 45 |
| `silver_input_profile` | `20261219T203109-0702076ecfc0` | 66 | 189 |
| `silver_input_reports` | `20261219T205218-45517e4440d8` | 4 | 0 |
| `silver_application_report_metadata` | `20261219T205248-222add0216ac` | 52 | 107 |
| `silver_catalogue` | `20261219T211554-9672247acfac` | 6 | 27 |
| `silver_input_libc` | `20261219T212158-7fb2965c0e88` | 0 | 0 |
| `silver_report_projection_audit` | `20261219T213604-8fcfe593a2f6` | 2 | 16 |
| `silver` | `20261219T205415-38a4a5c18d20` | 46 | 238 |
| `silver_library_reports` | `20261220T010243-a94ff839dbe2` | 470 | 4556 |

The repaired report unit discharged 5,026 checks across 348 entities,
including the three failures from the preceding run. The caller and
all helper checks used level 2 with CVC5, Z3 and Alt-Ergo, 60 seconds
and 4,000 MiB per prover. No source contract or proof policy was relaxed.

### Complete Linux audits

Both audits used the integrated revision `ac4519e3a9`. They ran in
sequence on guest CPUs 0–7 with eight workers and a 65,536 KiB stack.

* [Lean](lean-complete.json) ran with provenance in
  `20261220T034341-9dab65802cda`. The complete project and
  [focused run](lean-focused.json) used the same 3,305 source and
  configuration inputs and Lean 4.34.1 tools. The import closure of
  `Silver.Audit` with the axiom audit covered all 3,186 modules.
  All 3,188 workspace input hashes and 19,108 build artifact hashes
  matched. With eight threads per Lean process the cached build
  and fresh axiom audit took 138.547 seconds. The audit checked
  308,678 declarations against `propext`, `Classical.choice` and
  `Quot.sound`. This run did not request a clean build or kernel replay.
* [Native](native.json) ran with `dev.py prove --full` in
  `20261220T034646-4a3831f00d92`. It took 6,281.850 managed seconds
  with existing full-policy sessions and cache entries. The complete
  manifest bound 2,776 inputs, including 168 tracked files checked
  against the commit. The live and archived reports and provenance
  matched. All 2,632 flow and 22,283 proof checks passed in 89 units
  with 1,657 entities. We checked the 31,775 SARIF results against
  the unit records and reconciled diagnostic locations. The 755
  retained Why3 sessions contained 57,221 proved goals.

All 70,473 groups of solver attempts had a valid result. Individual
attempts include timeouts, signals, interruptions and one Z3 memory
failure on `silver_output_profile.adb` at 6527:32. CVC5 and Alt-Ergo
both proved that assertion. The 448 recursive-contract and variant
notes, 6,279 trusted arithmetic notes, seven array-initialization
advisories and 45 operator-reassociation advisories remain visible.
The inventory distinguishes 19 imported and 62 vendor specification
entities. The four caller-only sites in the image model and the one
in the driver are retained. The [external boundary](../../trusted-boundary.md#standard-input)
still applies.

All ten focused comparisons matched the full audit on check records,
entity modes and diagnostic locations. The initial comparison flagged
eight GNATprove version hashes. Its version output embeds the installation
paths of Alt-Ergo, CVC5 and Z3. We checked all twelve executable hashes,
paths relative to each installation and original version hashes. Replacing
only those three exact labels made the version outputs identical.
The inventory preserves the direct comparison and the result after path
review. It abbreviates the checkout prefix in the native command and
retains tool hashes instead of local installation paths.

## Review and elapsed work

The owner selected this increment after the local study merged on
December 19. From the width trial at 20:19 UTC to the end of the
complete native audit at 05:31 UTC on December 20, about 9 hours
12 minutes elapsed. Focused jobs and regression overlapped. The
complete compiler and Lean audits each ran once on the final inputs.
These observations cover Linux x86-64. No new macOS run or CI
execution is claimed.

The [Rosetta assessment](../../../rosetta/assessment-line-input-20261219.md)
adds `bounded-line-input` with no newly completed Rosetta tasks.
Run
`20261219T210737-b4e5b915f728` rendered 1,782 tasks. We verified
twenty stage positions. The
next sizing question concerns two independent sessions. One local
reader cannot establish isolation or transport behavior.

### Independent disposition

The final review covered `ac4519e3a9b4ce0ff5cd8ac0e5de5dfe692d4ba5`
against main `ee9797af91`. The reviewer rechecked the ALI correction,
the three witness loops and the final 487,899-byte policy reconstruction.
The separate terminal review compared all 168 native Git inputs and
91 report hashes, the policy and lock namespaces, the ten focused
comparisons and the three installation-dependent solver labels. It also
confirmed the alternate valid results for the Z3 memory failure.
The reviewer found no outstanding delivery blocker. The owner retains
the feature merge decision.

The first focused report run was interrupted after 2,881 managed seconds.
The second failed after 10,968 seconds. The two unsuccessful normalized
caller trials took 509 and 517 seconds. The successful whole report unit
took 9,577 seconds. The separate driver took 11,500 seconds on one CPU.
These durations include concurrent jobs and must not be added to estimate
wall time.

The table records the assigned reasoning effort and the model family and
version in the available session archive. Effort was not independently
reported. Output tokens and computed USD estimates are per subthread
through the archived activity available at 05:33 UTC. The archive ends
before the last terminal review. It supplied no lead usage for this
interval. The lead handled integration, verification, the game and
delivery records. Lead runtime settings and a complete delivery cost
are unavailable.

| Work | Model and selected effort | Result or repair | Output tokens | Estimated USD |
| --- | --- | --- | ---: | ---: |
| Native reports and policy | GPT-6.3 Astra Max | Reader duties and map, projection and witness repairs through `644a062733` | 148,179 | 43.69 |
| Compiler and source reader | GPT-6.3 Astra Max | Bounded recognition, scanner correspondence and dispatch | 124,345 | 30.67 |
| Proof and effects | GPT-6.3 Astra Max | Typed execution and original Main guarantees | 80,278 | 21.20 |
| Native review | GPT-6.3 Astra Max | Catalogue, source and auditor findings addressed during integration | 13,440 | 5.53 |
| Semantic review | GPT-6.3 Astra Max | Rechecked publication and report correspondence at `d2a331d3f9` | 10,380 | 5.27 |
| Delivery review | GPT-6.3 Astra Max | ALI issue at `9df884ebc1` fixed. About three minutes initially, two minutes on final code and 95 seconds on terminal evidence | 10,099 | 4.37 |
| Regression review | GPT-6.3 Astra Extra High | Coverage corrected at `b8fa2629bc`, extended at `5de93c2965` and confirmed at `ac4519e3a9`. About 165, 29 and 54 seconds | 11,934 | 2.40 |
| Evidence inventory | GPT-6.2 Sol Extra High | Native journal and report comparison, later extended by the lead for installation paths and caller-only diagnostics | 12,509 | 0.46 |
