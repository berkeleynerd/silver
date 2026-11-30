# Remaining native package contracts — 2026-11-27

Linux x86-64, issue #416 / draft PR #424. Selected proof setting GPT-6 Astra
Max; actual runtime model/effort is not independently exposed. These are
canonical whole-helper `scripts/dev.py prove --subprogram` checks, retaining
the complete flow/proof contract, unchanged input domain, level 2,
cvc5/z3/altergo and the unchanged 30-second timeout. Each run reserves two
workers within the shared eight-CPU host. The summary and managed ledger retain
actual affinity, source/input hashes, target coverage and precise timings.

The retained Main/Analyze failures on November 27 exposed three composite Main
preconditions and one application body-prefix precondition. The new Signature
and Spec contracts export preservation of `Info.Units` on every return, with
loop invariants retaining the same fact. They accept the same arbitrary metadata
as before, including rejected declarations. The Main diagnostic decomposes the
existing metadata/name/context/flow/catalogue facts into checked Static assertions
and names its existing input expression. All original preconditions and
postconditions remain; no obligation or executable branch is removed.

| Complete helper | Canonical run | Outcome |
| --- | --- | --- |
| `Package_Signature_At`, body declaration 8395 | `20261127T184159-a0acf00fba2f` | 79/79 (14 flow, 65 proof), selected entity `all`; 1,020.794 seconds. |
| `Package_Spec_At`, body declaration 8581 | `20261127T185933-2055189d72e9` | 45/45 (9 flow, 36 proof), selected entity `all`; 362.113 seconds. |
| `Package_Main_At`, body declaration 9492 | `20261127T190610-5f1996739339` | Failed: 5 flow and 45/47 proof rows passed, selected entity `all`; 1,471.699 seconds. |
| Complete Package_Bindings unit, strengthened `Valid_Metadata` | `20261127T193818-29ae74a7539e` | 151/151 (28 flow, 123 proof), all 15 selected entities `all`; 42.949 seconds. |
| `Package_Main_At`, body declaration 9492, verified metadata projections | `20261127T193939-4dba03f7ee42` | 52/52 (5 flow, 47 proof), selected entity `all`; 810.944 seconds. |
| `Analyze_Application`, body declaration 9590, preserved unit spans | `20261127T195352-f016f03f782d` | 30/30 (5 flow, 25 proof), selected entity `all`; 124.790 seconds. |
| Complete Output_Profile unit and existing-helper reconciliation | `20261127T195636-5b2a2f886237` | Failed: 697/697 flow and 5,186/5,194 proof checks passed; 298 selected entities `all`; 36,602.364 seconds. |

The source for this checkpoint is Output_Profile SHA-256
`f91894e7a0f7088abd621313e731b71424fd031783faa5d8b9a2f3a180f699da`.
Each run subdirectory retains checked source snapshots, full selected SPARK
and SARIF reports, output summary, raw command log and managed ledger. Source
bytes were compared to each recorded managed input hash before retention.
The separate [namespace packet](../namespace-regressions/README.md) retains the
#426/#427 implementation fixes, actual frontend controls and direct caller checks.

The containing-unit existing-helper gate finished unsuccessfully on November 28;
the terminal reconciliation below supersedes the earlier pending inventory. The
four public wrappers have complete selected coverage and every reported check
passed. Complete native, Lean, original-source correspondence and final
regression/sample checkpoints remain required; these focused results do not
establish feature completion.

## Main failure and next focused check

The complete Main selection passed its metadata, context, flow, catalogue,
body and `Application_Tail` assertions/preconditions. Two Static assertions
remain unresolved at 9503 and 9505: `Valid_Name` for the package name, and
`Info.Units (Main_Body).First <= Text'Last + 1`. CVC5 returned unknown and
Z3/Alt-Ergo timed out; no counterexample was produced. The preceding
`Valid_Metadata (Text, Info)` assertion passed. The public declaration of
that predicate exports no postcondition, although its body directly implies
both failed facts.

The [failed run](20261127T190610-5f1996739339/summary.json) retains every
selected SPARK row, the failed rows, SARIF, full log, managed ledger, Why3
session/shapes and matching source snapshots, including the Package_Bindings
specification and body. Its [managed diagnostic](20261127T190610-5f1996739339/diagnostic.json)
records the next hypothesis before another attempt.

The lead authorized a minimal `Valid_Metadata` true-result postcondition
exporting the two existing projections, with its full input domain and body
unchanged. `Valid_Name` must precede the Main bound with `and then`: it
establishes a one-based, nonempty, bounded text before the addition
`Text'Last + 1` is evaluated. The next native gate is the complete
Package_Bindings unit after lead integration and source-witness alignment,
then the complete Main helper. No native retry was started at this failure
checkpoint.

The next whole-unit check, `20261127T193818-29ae74a7539e`, passed all 151
checks against Package_Bindings specification SHA-256
`dbcb91fe15d79508705cd56f93917d37ce5c9898a0205cfea5c158d2512e9d26`.
Both the new postcondition at specification line 166 and the guarded
addition's overflow check at line 169 passed. `Valid_Metadata` retains its
full unconstrained `Text`/`Metadata` domain, and all 15 selected unit entities
have independent `all` coverage. The body and Output_Profile hashes remain
unchanged. This verifies the strengthened callee and its package-local callers;
the consuming Main check is a separate required gate.

That complete Main gate passed in `20261127T193939-4dba03f7ee42`: all 52
checks, including both previously unresolved assertions at 9503 and 9505,
are proved. The report independently selects `Package_Main_At` with `all`
coverage, the final-policy solver set and unchanged 30-second timeout.
Output_Profile still has SHA-256 `f91894e7a0f7088abd621313e731b71424fd031783faa5d8b9a2f3a180f699da`;
no Main body, precondition, input domain or obligation was changed for this
successful retry.

The complete Analyze_Application selection also passed all 30 checks in
`20261127T195352-f016f03f782d`, including its previously unresolved
Package_Body_At precondition (now at 9616). The verified Signature/Spec
preservation contracts retain the original unit spans across declaration
reading; Analyze's full declared domain and body are unchanged. Its own
selected report has `all` coverage under the same final-policy settings.

## Existing helper reconciliation

The [separate inventory](../../bounded-library-packages-416-20261122/native-package-contracts/changed-output-profile-helpers.json)
contains 11 changed existing declarations and 30 further changed bodies. Its
own coverage record explicitly leaves their focused contracts/callers pending.
The shared managed history was reconciled through the present Spec success;
no complete Output_Profile or compiler proof after the #416 changes is present.
The latest prior complete compiler success, `20261121T191055-5cced625eb47`, used
Output_Profile SHA `5785341f0fb90656f8db5b34cc23687fa30e3d5863a59761450167868fd56624`,
exactly the `1fac6fa133` baseline. Its readers lack the new qualifier parameters,
expanded parser records and validity predicates. That success therefore does
not establish the expanded current helper domains.

Ten changed declarations still have no current-domain whole-helper success:
`Lookup_Subtype_Model`, `Lookup_Subtype`, `Lookup_Boolean_Model`,
`Lookup_Boolean`, `Indexed_At`, `Value_At`, `Expression_Step`, `Expression_Tail`,
`Expression_At`, and `Read_String_In_Flow`. `Call_After` is the eleventh and now
passes the complete 19-check selection.

The inventory records 34 distinct direct callers of those changed declarations.
`Call_After` is freshly checked. Retained successes for `Static_Boolean_Primary`
(24 checks), `Visible_State` (12) and `Package_Callee` (11) remain applicable as
focused helper evidence: their complete tokenized headers/bodies match, all
inherited declarations and helpers preceding Package_Word match, every external
contract file named in the selected report has the same recorded hash, and none
of the four internally changed helper headers occurs in those reports. Selected
entities have `all` coverage under the canonical focused policy. No rerun is
required merely because their enclosing file has unrelated changes. Fresh
complete final-source assurance/provenance remains mandatory.

After the metadata projection repair, the whole Package_Bindings specification
hash differs from that historical comparison. An additional review in the JSON
confirms every byte outside the `Valid_Metadata` declaration is unchanged.
The retained Visible_State report uses only `Valid_Name`; Package_Callee uses
`Lookup_Routine` and `Same_Name`; Static_Boolean_Primary uses no Package_Bindings
contract. Those declarations and the complete body remain identical, so the
three helper successes still apply. The new whole Package_Bindings unit check
also passes; no duplicate helper run is needed for this unrelated strengthened
predicate.

The remaining 30 caller selections are `Array_Declaration_At`,
`Array_Declaration_Model`, `Array_Type_At`, `Assignment_At`, `Basic_Body`,
`Boolean_Atom_After`, `Boolean_Declaration_At`, `Boolean_Target`, `Callee_At`,
`Character_At`, `Character_Declaration_At`, `Comparison_At`, `Expression_At`,
`Expression_Step`, `Expression_Tail`, `Function_Type_At`, `Lookup_Boolean`,
`Lookup_Subtype`, `New_Name_Allowed`, `Output_At`, `Primary_Model`,
`Procedure_Callee_At`, `Read_Primary_Into`, `Read_Relation_Into`,
`Read_String_In_Flow`, `Relation_Model`, `Scalar_Type_At`,
`String_Declaration_At`, `Subtype_Declaration_At`, and `Value_At`.
After overlap, **33 unique contract/caller selections remain uncovered**.

Another 17 inventory bodies lie outside that union. `Argument_At` now passes
its complete 21-check selection. The remaining 16 are listed individually in
[existing-helper-reconciliation.json](existing-helper-reconciliation.json),
with current locations and applicability status. They remain part of the
required final audit; the four changed validity predicates directly contribute
to the expanded contracts and must be included when selecting their affected
callee checks. This inventory does not prescribe 16 duplicate standalone runs.
The old `Bare_Target` attempt failed during global-contract generation at an
unrelated package expression before its selected obligations, so it supplies
no complete-helper success.

The JSON retains precise locations, source comparisons, selected coverage,
external dependency hashes and run identities. This is an uncovered-work
assessment, not a successful proof or permission to enter the complete native
checkpoint. Coordinate a canonical focused selection that covers the remaining
contracts/callers and applicable changed callees, then perform the mandatory
complete final native audit.

## Terminal containing-unit reconciliation — November 28

Run `20261127T195636-5b2a2f886237` ended at **06:06:41 UTC** with exit 1,
after **36,602.364 seconds** (10 hours 10 minutes). It used two workers on CPUs
2–3 and the canonical 30-second policy captured at launch. The report reached
`PROGRESS_PROOF` / `STOP_REASON_NONE`. Every selected entity has `all` coverage;
all 697 flow checks and 5,186 of 5,194 proof checks passed. No flow/proof checks
were skipped and no `pragma Assume` was present. The ordinary contract/effect
assumption dependencies and all 139 advisory/inlining diagnostic rows remain in
the complete report; the failed run is not promoted to successful audit evidence.

The [58-helper reconciliation](20261127T195636-5b2a2f886237/helper-coverage.json)
finds independent `all` coverage for every inventoried name. All reported checks
passed for 56 names, including `Analyze_Model` (2), `Analyze` (8),
`Is_Application_Member` (2), and `Accepts_Application` (3). The two inventoried
array-declaration helpers retain three failures each. Two additional parameter
helpers outside that historical inventory each retain a failure, so the complete
report has **eight unresolved checks across four helpers**:

| Helper | Source locations in `silver_output_profile.adb` | Final diagnostic |
| --- | --- | --- |
| `Array_Declaration_Model` | 2262:73, 2263:73, 2264:75 | Range checks: cannot prove lower bound for `Type_First`. |
| `Array_Declaration_At` | 2606:73, 2607:73, 2608:75 | Range checks: cannot prove lower bound for `Type_First`. |
| `Parameter_Step` | 6895:17 | `Equal_Name` precondition: cannot prove `Right_First < Right_After`. |
| `Procedure_Parameter_Step` | 7182:17 | `Equal_Name` precondition: cannot prove `Right_First < Right_After`. |

At each unresolved root CVC5, Z3 and Alt-Ergo report `Timeout` with normalized
time 30; the counterexample attempt reports `Timeout` 10. No counterexample was
produced. The array diagnostics are implicit range checks at the standard-type
hiding guards, rather than failed `Name_Is` preconditions. The parameter calls
compare the span `Skip_At (Text, Start) .. Value.After`. These final mappings
confirm the earlier provisional Why3-root diagnosis. The isolated
[60-second Model probe](../../bounded-library-packages-416-20261128/native-60-second-helper-probes/README.md)
also failed the same three array checks and does not justify repeating unchanged
Model/At probes.

The existing, unchanged contracts of `Scalar_Type_At` (24 checks),
`Array_Type_At` (15), `Function_Type_At` (18) and `Formal_Type_At` (11) all passed
in this unit run. A proposed repair is to export the success-position and
consumed-name-span facts already implied by the type readers, preserving their
bodies and full declared domains. The exported facts, their full-domain callee
proofs and all affected caller checks are still pending; no such source or
contract change is included in this evidence. The next focused work must be
coordinated with the lead before another expensive check. A complete native
compiler audit remains a separate required checkpoint.

All **2,641 captured inputs** and **12 recorded tool binaries** matched an
independent rehash after termination, before any prepared policy-script
integration. The [terminal audit](20261127T195636-5b2a2f886237/terminal-audit.json)
retains exact recheck time, tool identities, coverage, every unresolved report
row and hashes for 23 compressed artifacts. Those artifacts include complete
events/logs, selected SPARK and text/SARIF reports, matching source snapshots,
and Why3 input/session/shapes for all four failing helpers. Every compressed
artifact was decompressed and hash-checked after retention.

This terminal collection used the existing native evidence worktree. Selected
policy is Sol High for routine retention and Astra Max for uncertain diagnosis;
the live model/effort, agent elapsed time and token/cost measurements are not
independently exposed. The measured native duration above is not whole-team
cost. No source mutation, new proof run or GitHub publication occurred during
this terminal collection.
