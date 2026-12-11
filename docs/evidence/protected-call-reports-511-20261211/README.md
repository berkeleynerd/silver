# Protected-call report controls

GNATprove FSF 16.1.0 issued one ceiling obligation for each reachable protected singleton on the pinned Linux host. The producer recorded a locking call for a directly spelled protected procedure or getter even inside a static false branch. A static false branch around an ordinary wrapper removed that wrapper's direct-call edge. The ordinary edge inside a reachable wrapper can also disappear. These distinctions determine whether deleting a Main ceiling record must fail the audit.

| Source in Main and the package | Main ceiling records |
| --- | ---: |
| Direct getter | 1 |
| Unused singleton with analyzed operation and wrapper bodies | 0 |
| Static false branch containing a direct protected procedure or getter | 1 each |
| Static false branch containing an ordinary wrapper call | 0 |
| Live ordinary wrapper containing a static false protected call | 1 |
| Live ordinary wrapper returning a protected getter | 1 |
| Live chain of two ordinary wrappers | 1 |
| The same chain with its internal ordinary call beneath a static false guard | 0 |
| Ordinary and protected procedures both named Increment | 1 |
| Empty counted loop containing a direct protected call | 1 |
| Tabbed Main declaration and CRLF source lines | 1 |
| Unused singleton and two non-ceiling Main checks | 0 |
| Protected getter and the same two non-ceiling Main checks | 1 |

The fourteen direct producer controls each have a fresh project directory. The proof and native compiler read the same three original author files, the indexed naming clauses, the Ravenscar and sequential elaboration configuration, and the selected runtime. These are managed producer controls. They use the installed Image adapter during proof and run the native binder. The seven cases without a `production_` prefix used two workers on guest CPUs 6 and 7 and verbose tool output. The seven with that prefix used one worker on CPU 7 and the production proof options. The experimental runner requires its separate proof output subdirectory. The trailing gprbuild option `-gargs` keeps the runner's worker switch outside Ada compiler arguments. An initial chain build passed the switch to GCC and failed before compilation. The recorded replacement built and bound the same source. The fourteen direct producer controls end at native compilation and binding.

The manifest contains original source, GPR, configuration, the complete six production-format reports, SARIF, the textual summary, both indexed ALIs at the phase-one and final locations, Main's GNAT-to-Why work order when emitted, and the indexed native ALIs. The source/runtime provider matches the [#508 production packet](../protected-objects-508-20261211/README.md). Blob names are SHA-256 digests of the original uncompressed bytes. The manifest records both managed run IDs and command argument vectors for each case. [Case manifest](cases.json)

In the ALIs, the `QQ SPARKVERSION FSF 16.1.0` section contains one counted `EK_DIRECT_CALLS` entry per analyzed subprogram and for the elaborated package. A locking caller additionally has an `EK_LOCKING_CALL` entry naming the original singleton and one operation. GNAT stores one representative operation per target in this data. An analyzed unit issuing a locking call on the singleton registers an `EK_PROTECTED_INSTANCE` row with `DEFAULT_PRIO`. GNATprove can register the singleton in Main alone when ordinary package code makes no locking calls. Each selected ALI ends in `GG EK_END_MARKER`. The corresponding final and phase-one ALIs were separate byte-identical files in all fourteen runs. An ordinary source declaration named Increment and the protected operation have distinct owner symbols and declaration locations.

The independently emitted Main work order contains a `W_ASSERT` with a `W_LOC_LABEL` and a `W_LABEL` carrying `vc:annotation` and `GP_Check:<number>:VC_CEILING_PRIORITY_PROTOCOL:main.adb:<line>:<column>`. The raw Main proof record uses the same declaration site and the original qualified singleton in its success message. Three zero-ceiling controls lacked a Main work order, while their application and runtime reports completed. A fourth zero-ceiling control calls an ordinary Seed function and performs guarded arithmetic. Its Main work order and proved overflow and division records exist. The protected-getter counterpart has the same two arithmetic checks plus the single registered ceiling. An unused object's package still includes the original singleton, its unused operations and the getter's termination witness. Direct static-false and empty-loop acquisition show why imports and assumptions alone cannot select ceiling cardinality. The assurance boundary continues to include correct, complete producer generation from the selected original units.

The three integrated controls use the built Silver compiler and its normal `silver run` entry point on Linux. Each retained workspace contains byte-identical copies of the three author files, the selected configuration, both sets of indexed ALIs, the reports, the Main work order and the binder ALI. The transcript includes proof, compilation, binding and the program output. Each run used one worker on CPU 2. The manifest records the run and the SHA-256 of the receipt reader used. [Case manifest](cases.json)

| Case | Main proof obligations | Program output | Managed run |
| --- | --- | ---: | --- |
| Integrated getter | One ceiling | 0 | `20261211T052850-3ebe9f778c6a` |
| Seed and guarded arithmetic | Overflow and division | 45 | `20261211T053907-3e8a592760f0` |
| Protected getter and guarded arithmetic | Overflow, division and one ceiling | 90 | `20261211T054017-abe65d8396f5` |

Both integrated arithmetic controls use `V > 0` to give the divisor a positive lower bound. Their direct GNATprove counterparts use `V /= 0` while the incoming interval spans both signs. The Silver source reader rejects those two inputs at admission. The independent auditor checks their original reports as producer evidence. The native policy checks the corresponding admitted inputs. [Integer guard refinement](../../../language.md#integer-objects-expressions-and-comparisons)

Managed run `20261211T054502-bb149d4f7d73` passed 19 report tests on Linux. The Python auditor checked all 17 original report sets. The native probe checked both Main and package policy on the 15 Silver-admitted originals and confirmed admission rejection for the two producer-only division controls. Both readers also rejected the tested missing, duplicate, misplaced and inconsistent records and accepted either emitted label order. [Regression suite](../../../tests/test_protected_reports.py)

The later Linux suite `20261211T060023-e9b67db597f0` passed twenty methods with one worker on guest CPU 4. It adds a directory/stem String control whose last index is `Positive'Last`, preserving arbitrary Ada String origins at the public receipt entry point. `20261211T061253-eac9f1015b5e` passed the two populated-work-order methods after adding independent SARIF/summary disagreement checks for each erased overflow or division record.

Focused final-policy native successes include the metadata unit (`20261211T045658-e3ec977d6a9f`, 157 checks), the complete `Coordinate_Digits` helper (`20261211T060046-4844c0c3981c`, two flow and six proof checks), `Same_Coordinate_Digits` (`20261211T060923-fc175ecf266e`, two flow and one proof check), and `Mixed_Coordinate` (`20261211T061100-8414c08f45a0`, one flow and fourteen proof checks). Each of the last three selected exactly its named entity. The checked logical-equality predicate connects equal-bound Ada Strings to the decoder's function identity; the equivalence includes missing, malformed, overlong and valid physical-coordinate fields. The preceding equality attempt `20261211T060159-8fb6a384cad6` reached the prover's time/memory limits and remains recorded with its diagnosis. Full receipt, report-policy, driver and integrated assurance checks remain outstanding.

The complete receipt `Spelling` and `Resolve` helpers passed seven and ten checks in `20261211T061417-8a5a70c2a497` and `20261211T061634-2efae4e46cef`. `Consume_Word` initially lacked the lower bound of `Number`'s output at its narrower counter assignment. The explicit result contract now states the whole `0 .. Limit` interval, including failed parses, without changing inputs or executable behavior. `Number` passed one flow and eight proof checks in `20261211T062548-fba9e20fac4e`; its `Consume_Word` caller passed one flow and seventeen proof checks in `20261211T062709-331bf9932662`. Each focused check selected exactly the named entity. The earlier metadata success used an older specification; the current physical-stem specification still requires its own unit check.
