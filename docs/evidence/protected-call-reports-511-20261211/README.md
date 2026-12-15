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

The first three integrated controls use the built Silver compiler and its normal `silver run` entry point on Linux. Each retained workspace contains byte-identical copies of the three author files, the selected configuration, both sets of indexed ALIs, the reports, the Main work order and the binder ALI. The transcript includes proof, compilation, binding and the program output. Each run used one worker on CPU 2. The manifest records the run and the SHA-256 of the receipt reader used. [Case manifest](cases.json)

| Case | Main proof obligations | Program output | Managed run |
| --- | --- | ---: | --- |
| Integrated getter | One ceiling | 0 | `20261211T052850-3ebe9f778c6a` |
| Seed and guarded arithmetic | Overflow and division | 45 | `20261211T053907-3e8a592760f0` |
| Protected getter and guarded arithmetic | Overflow, division and one ceiling | 90 | `20261211T054017-abe65d8396f5` |
| Long package and protected singleton names | One ceiling | 0 | `20261211T072244-0b7b117a2652` |
| Getter with a protected procedure declaring an `out` formal | One ceiling | 0 | `20261214T152557-736dc8a3b3a5` |

The additional long-name control uses a 75-byte logical package and a 72-byte singleton, with 1,836 original source bytes. Its indexed GPR maps the package to `pkg_unit.ads` and `pkg_unit.adb` without changing source contents. Managed compiler build `20261211T072226-ea326441da6f` and the table's actual `silver run` used one worker pinned to guest CPU 4. The run passed all 70 producer checks, compiled, bound and executed. The retained fixture includes the original author files and byte-identical source snapshots, configuration, runtime, both ALI phases, Main work order, six reports, SARIF, summary, native/binder ALIs and transcript. [Case manifest](cases.json)

The protected-output control ran `silver run` on Linux x86_64 with one managed worker on guest CPU 6. The producer discharged 71 checks, including separate initialization witnesses for `Counter.Increment.Seen` and `Snapshot.Result`. The native build, bind and execution succeeded. The retained author sources match the compiled snapshots, and both indexed ALI copies agree byte for byte. The replay removes only the protected procedure's initialization record. [Case manifest](cases.json)

The paired report tests exercise missing, fabricated, misbound and duplicate locking rows, disagreement in the selected package specification checksum, an explicit protected priority, and fabricated direct calls to package routines. They also exercise incorrect Main work-order goal coordinates and file, unreadable and dangling work orders, forbidden check classes for protected owners, a ceiling witness in the package report, and justification fields on the Main ceiling witness. Genuine absence is accepted in a zero-ceiling case, and a symlink to a regular work order is accepted. The Python reader also rejects a FIFO without waiting for a writer. The native reader assumes stable, regular artifacts in the private producer workspace. [Regression suite](../../../tests/test_protected_reports.py)

Both integrated arithmetic controls use `V > 0` to give the divisor a positive lower bound. Their direct GNATprove counterparts use `V /= 0` while the incoming interval spans both signs. The Silver source reader rejects those two inputs at admission. The independent auditor checks their original reports as producer evidence. The native policy checks the corresponding admitted inputs. [Integer guard refinement](../../../language.md#integer-objects-expressions-and-comparisons)

Managed run `20261211T054502-bb149d4f7d73` passed 19 report tests on Linux. The Python auditor checked all 17 original report sets. The native probe checked both Main and package policy on the 15 Silver-admitted originals and confirmed admission rejection for the two producer-only division controls. Both readers also rejected the tested missing, duplicate, misplaced and inconsistent records and accepted either emitted label order. [Regression suite](../../../tests/test_protected_reports.py)

The later Linux suite `20261211T060023-e9b67db597f0` passed twenty methods with one worker on guest CPU 4. It adds a directory/stem String control whose last index is `Positive'Last`, preserving arbitrary Ada String origins at the public receipt entry point. `20261211T061253-eac9f1015b5e` passed the two populated-work-order methods after adding independent SARIF/summary disagreement checks for each erased overflow or division record.

Focused final-policy native successes include the metadata unit (`20261211T045658-e3ec977d6a9f`, 157 checks), the complete `Coordinate_Digits` helper (`20261211T060046-4844c0c3981c`, two flow and six proof checks), `Same_Coordinate_Digits` (`20261211T060923-fc175ecf266e`, two flow and one proof check), and `Mixed_Coordinate` (`20261211T061100-8414c08f45a0`, one flow and fourteen proof checks). Each of the last three selected exactly its named entity. The checked logical-equality predicate connects equal-bound Ada Strings to the decoder's function identity; the equivalence includes missing, malformed, overlong and valid physical-coordinate fields. The preceding equality attempt `20261211T060159-8fb6a384cad6` reached the prover's time/memory limits and remains recorded with its diagnosis. The later receipt and report-policy checks are recorded below; complete integrated assurance remains outstanding.

The complete receipt `Spelling` and `Resolve` helpers passed seven and ten checks in `20261211T061417-8a5a70c2a497` and `20261211T061634-2efae4e46cef`. `Consume_Word` initially lacked the lower bound of `Number`'s output at its narrower counter assignment. The explicit result contract now states the whole `0 .. Limit` interval, including failed parses, without changing inputs or executable behavior. `Number` passed one flow and eight proof checks in `20261211T062548-fba9e20fac4e`; its `Consume_Word` caller passed one flow and seventeen proof checks in `20261211T062709-331bf9932662`. Each focused check selected exactly the named entity. The current metadata specification, including the physical package stem, passed its complete unit in `20261211T063420-74322abaa299`: 27 entities, 52 flow and 107 proof checks. This supersedes the earlier 157-check evidence only for the changed inputs.

The receipt's complete `Read_Unit` and public `Assess` helpers passed seventeen and thirty-two checks in `20261211T062830-add79aa7cbe1` and `20261211T063210-d8a13d961d56`. `Assess` was selected at its specification declaration. Its earlier body selector proved the checks but failed the runner's whole-helper coverage audit, so that attempt is not standalone evidence.

Whole-unit attempts `20261211T063518-6497dc98cccb` and `20261211T064516-ca73d977083d` exposed contextual `INEFFECTIVE` warnings when GNATprove expanded uncontracted scanner helpers into fixed-token calls. The first also reported possible uninitialized bytes in the shell argument's returned prefix. The quoting buffer now has explicit initialization; `Shell_Argument` passed one flow and twenty proof checks in `20261211T063904-d0b537a58152`. The scanner contracts state its actual ownership boundary: scope and token events preserve lexer fields, while a byte advances the quote, escape and digit flags. These static contracts preserve all declared inputs, including inconsistent incoming flag combinations, and suppress no warning.

| Complete scanner helper | Managed run | Flow checks | Proof checks |
| --- | --- | ---: | ---: |
| `Scope_Event` | `20261211T065911-a746bb4ea78c` | 1 | 8 |
| `Event` | `20261211T070030-748d8b395f8a` | 5 | 11 |
| `Model_Byte` | `20261211T070500-e805b483ba0a` | 1 | 5 |
| `Read_Model` | `20261211T070620-d58136c2d483` | 4 | 9 |

Every helper row selected exactly its named entity under the canonical final proof policy on Linux, using one worker pinned to guest CPU 4. The complete receipt unit then passed `20261211T070818-024c8cb3a475`: 27 entities, 51 flow and 171 proof checks, in 87.756 seconds. It includes all scanner contracts and the initialized quoting buffer, with no remaining warning-policy failure. Later unit results are recorded below; complete integrated native proof, Lean correspondence and broad assurance remain outstanding.

The first combined protected long-name run, `20261211T071106-94dee21f0334`, passed all 70 producer checks but failed the Main policy before compilation. Its 75-byte package and 72-byte singleton exposed a diagnostic-spelling distinction: GNAT formats the quoted ceiling name in mixed case, independently of the original Ada spelling. The original reports remain in the controls workspace's `.silver/linux-x86_64/program-gVcn2n`. Diagnostic run `20261211T071419-f3814e933126` confirmed native receipt `REQUIRED`, Main policy `FALSE`, package policy `TRUE`; changing only the diagnostic name's letter case in an isolated copy made both policies pass. The independent auditor rejected the same original ceiling witness.

The repair keeps the producer phrase exact and compares only its quoted Ada name with ASCII case folding. Bounded and raw native comparators use the same exact-prefix parameter, including their correspondence proof. The independent auditor checks the exact phrase and qualified ASCII name separately. Paired suite `20261211T071656-658b18296018` passed all 22 methods, including accepted lower/upper/mixed-case identities and rejected altered phrase, missing scope separator and wrong object. This earlier suite had the original seventeen report sets; the successful long-name proof/build/run above adds an eighteenth set. The expanded paired suite `20261211T072356-3b678dcffe07` passed all 22 methods against those eighteen sets, including sixteen admitted originals and the two explicit source rejections.

| Complete message helper | Managed run | Flow checks | Proof checks |
| --- | --- | ---: | ---: |
| `Case_String_Equal` | `20261211T071739-482fe46f05c8` | 1 | 15 |
| `Raw_Case_String_Equal` | `20261211T071846-a642a78f59c4` | 1 | 18 |
| `Mixed_Case_String_Equal` | `20261211T071953-9f1acf109f4f` | 1 | 4 |
| `Ceiling_Message` | `20261211T072100-1753c4a25406` | 1 | 2 |
| `Record_Policy` | `20261211T072436-70659b1bd984` | 2 | 146 |
| `Record_OK` | `20261211T072747-8324395e779b` | 2 | 156 |
| `Raw_Record_Policy` | `20261211T080138-9b8e5962a1b5` | 2 | 1 |
| `Mixed_Record_Congruence` | `20261211T080311-82eb2215a9fc` | 1 | 117 |

These final-policy checks selected exactly their named entities, including arbitrary prefix lengths and unchanged full string/span domains. `Record_OK` and `Mixed_Record_Congruence` completed in 2,023.059 and 2,661.447 seconds respectively, without a failed obligation or a warning-policy failure. The subsequent unit checks are recorded below.

The complete `silver.adb` driver unit passed canonical final-policy run `20261211T090805-636ef3ab6a7c`. It covered 15 entities, 44 flow and 230 proof checks. It used two managed workers pinned to guest CPUs 0–1 on Linux x86_64 and completed in 1,420.552 seconds. Its isolated checkout was bootstrapped natively with GNAT/GNATprove 16.1.0 and the GPRbuild 26.0.1 distribution. Compiler rebuild `20261211T090652-126d1a25923e` passed in 21.553 seconds. All 155 frozen source, tooling and project inputs matched the controls checkout before and after both stages. The driver body SHA-256 was `1604158e1604e4ab146dcc0a2ae5ba8478b3501b47f3d9e18fdc42ee4c36fdc5`, with integrated metadata specification `f999f720087910ef2437a87e38a5af59eb40f0e9387b7ae78b3db95fdd6287db` and the earlier library policy body `11577d1cc10cea86b5c0947dbddda7463ed206c762842887993da815d5b29c3a`.

The complete library-policy run `20261211T085146-fd2fece35ae1` finished with four unproved checks after 17,265.836 seconds. Its 303 entities contained 410 discharged flow checks and 3,836 discharged proof checks, with two field-precondition failures in `Mixed_Location` and one spelling-agreement assertion each in `Mixed_Imported_Name` and `Mixed_Function_Name`. The failed unit, its work orders and solver sessions remain retained; this is not whole-unit success.

The ghost `Mixed_Coordinate_Field` helper now exports field preservation, decoded coordinate equality and basic field observations together. Its complete contract preserves the full parent-field domain, including missing coordinates. `Mixed_Location` consumes this checked boundary for both line and column. Executable report policy and all existing preconditions are unchanged.

| Complete coordinate helper/caller | Managed run | Flow checks | Proof checks |
| --- | --- | ---: | ---: |
| `Mixed_Coordinate_Field` | `20261211T135322-322ce8aa92e7` | 1 | 14 |
| `Mixed_Location` | `20261211T135425-b28c3793b0cc` | 1 | 101 |

Both canonical final-policy runs selected exactly their named entity on Linux x86_64, with two managed workers and every descendant confined to guest CPUs 3–4. Their managed intervals were 54.209 and 376.612 seconds. The selected source body hash was `de215d3e4b17d71bf1b72c4fe5f775a70db72480315400dfc9be8fd7f7cf1bbb`. The coordinate bodies and their dependencies match the committed increment. That snapshot also contained pending name-proof edits outside these helper contracts. The subsequent name-helper run failed and stopped the queue.

## Qualified-name correspondence repair

The earlier imported/function-name failures came from the constructed String equality in the correspondence proof. A full-domain ghost join isolated the concatenation contract, but its source-name wrapper still failed the equality postcondition in `20261211T145646-753bb80863ed`. The retained Why3 task supplies the join contract and identical `Routine_Prefix`/source-slice arguments and bounds. Its helper contract and wrapper goal use different array constants for the same `"."` literal; both have byte 46 at bounds 1..1. No Ada value difference or concrete counterexample was established.

The qualified-name expressions now share `Name_Separator : constant String := "."`. This preserves the literal value, bounds, String concatenation overload and executable report policy. The new ghost helpers retain the complete representable concatenation domain and the original source-slice domain. Imported-name proof branches explicitly follow the existing enabled/Main-report guards, including failure states; existing public preconditions are unchanged.

| Complete helper/caller | Managed run | Flow checks | Proof checks |
| --- | --- | ---: | ---: |
| `Ghost_Joined_Name` | `20261211T160729-c0a773e3d3a0` | 2 | 8 |
| `Ghost_Routine_Name` | `20261211T160851-26a753dacdee` | 2 | 8 |
| `Mixed_Imported_Name` | `20261211T161117-02359029e6df` | 1 | 34 |
| `Mixed_Function_Name` | `20261211T161228-8d6d3d6f640f` | 1 | 35 |
| `Mixed_Procedure_Name` | `20261211T161339-a80bd9b72bac` | 1 | 20 |
| `Mixed_Entity_Name` | `20261211T161456-9d1040e9c1d1` | 1 | 32 |

All six runs passed canonical final-policy checks with exactly their named entity on Linux x86_64, using one managed worker and guest CPU 4. The checked library body was `669f061b439f9c9fe2a599eb168b3fdca4b540a72b46a8fe9e03015b4efe06cf` with integrated metadata specification `f999f720087910ef2437a87e38a5af59eb40f0e9387b7ae78b3db95fdd6287db`. Live agent model, effort, time, token and cost measurements are unavailable. [Name repair receipt index](name-proof-repair.json)

## Complete library report unit

Managed run `20261211T180450-acbe26bd95ba` completed the whole `silver_library_reports.adb` unit on Linux x86_64 using GNATprove FSF 16.1.0 and one managed worker pinned to guest CPU 4. The canonical final-policy run covered all 306 entities and discharged 4,307 checks, comprising 415 flow and 3,892 proof checks. The retained report shows zero justified, suppressed or unproved flow and proof checks and zero skipped checks or `pragma Assume` entries. The textual summary, selected SPARK report, SARIF, managed outcome and native log all record the completed unit. The retained reports include the producer's proof-limitation, operator-reassociation and Big_Integer validity advisories. The joined compiler audit remains responsible for applying the full warning and external-assumption policy. [Native receipt index](native-proof-receipts.json) · [Trusted boundary](../../trusted-boundary.md)

The run completed in 10,651.387 seconds with the focused solver cache retained from the interrupted run `20261211T161854-178f207f474f`. The coordinator and subsequent content comparison both verified all 2,711 prepared hashes against the actual working bytes of `tmp/protected-report-controls-511`. All 156 prepared inputs tracked at report integration commit `e6ff460fe3` matched the receipt. The archived managed journal contains the complete prepared input inventory and exact tool versions, command and allocation. The archive also holds the selected reports, journal and native log for the two coordinate checks, six name repairs, and the metadata, receipt and driver unit successes above. [Native proof receipts](native-proof-receipts.tar.gz)

These runs used the earlier `src/silver_output_profile.adb` with SHA-256 `770556666d215208685c33c1c422802313084862124bdcc22aa328387b10dba8`. The newer output-profile source in the #509 source/domain join has SHA-256 `884992f44a0acf99a901b629bebc27426c5b815e86fadf07a0d1d2bb28d2540d`. The report repair and fixture integration preserved the compiler's #514 physical package mapping, and the receipt covers the frozen native unit on its recorded inputs. The complete native audit, Lean correspondence and integrated regressions for the joined candidate require evidence on that candidate's own inputs.
