# PR #513 independent review of protected report capacity

**Verdict.** The #508/#511 change supports **265,326,519 projected bytes per Main or package report** under the documented pinned producer assumptions. I found no missing multiplicity, source reservation conflict or numerical blocker. One description of the native buffers needs correction. This review covers the retained size argument only. It does not establish whole-program proof completion or approve merging.

## Target and scope

I reviewed `cd4c28dd599837a189f2129f83066dfd4e7587ac` in `tmp/pr513-version-417`. The later `14c5b2dbe718801a611c48fb751d9750d18e9bd6` changed no reviewed input. I used the Oracle, the #508 and #511 briefs, `docs/protected-objects.md`, `docs/protected-objects-report-capacity.md`, the protected assurance and trusted-boundary sections, and the accepted #445 `docs/procedure-runtime-effects-report-capacity.md` and its package, expression, procedure and format predecessors. Capacity is a review of the producer and original source grammar. The Lean `ProtectedObserved` and `ProtectedToolNative` interfaces describe normalized evidence, with at most one Main ceiling in `ProtectedWhyOrder.Emitted`. They do not prove the JSON byte count.

## Source and producer

* `Silver_Application_Units` and `Silver_Output_Profile.Analyze_Application` use a shared 4,096-byte pool, and `Charge_Unit` spends the same budget of 63 across all three units. The three `Spark_Pragma_After` sequences contribute 63 token bytes. Package keywords add 28 and the singleton headers, private boundary and endings add 39. Reserving 128 of these 130 bytes leaves all five package-name and four object-name occurrences disjoint. `Protected_Spec_At`, `Package_Signature_At`, `Protected_Body_At` and `Package_Completion_At` require matched, ordered operations and all three operation-name occurrences. Expression completions are excluded for protected functions. A protected procedure needs at least 12 signature and 32 completion bytes. The 29-byte minimum remains necessary for ordinary procedures. A field or state needs at least seven bytes. Each explicit formal needs its own delimiter, name, colon, mode and type. The 585 state, 585 formal and 128 package routine slots and the 141 combined routine allowance suffice.
* `Component_Literal` permits a literal Boolean or one optionally signed integer. Static constraints use the existing operator and scalar-site allowances. In the archived SPARK revision `42554fc241fcd1fdf08d3a2feccb3f86912acbc0`, `gnat2why-subprograms.adb` lines 4378–4429 check one expression per initialized field. `gnat2why-expr.adb` lines 5245–5275, 12362–12391 and 23148–23159 exclude the second concurrent default traversal, update one field and skip a second declaration translation. `Package_Catalog`, `Resolve_Function` and `Resolve_Procedure` keep protected actions call-free. Getters use whole scalar assignments, including the allowed ordinary output prefix. Procedure calls cost a callee byte and statement semicolon. Each potentially written ordinary state also has a distinct two-byte assignment or writable-actual reservation beyond its declaration.
* I inspected the retained #416 `flow-control_flow_graph.adb` lines 6863–6948 and 7089–7141, the #370 initialization archive's `Make_Global_Attributes` and `Make_Implicit_Parameter_Attributes`, `flow_types.adb` lines 784–801 and `flow-analysis.adb` lines 945–1029, 1188–1446, 1843–1985 and 3215–3396. A direct external call has one receiver input and only procedures have its output. Flattening variables within a global output vertex creates no further output vertices. The ineffective-write branch emits at most one per vertex. Field-level imports and initialization successes are grouped by entire variable, with special handling for concurrent exports. Two extra receiver outputs per procedure site and four receiver diagnostics per scope are conservative. In the retained #508 two-field mailbox, Store has a single whole-object output, Snapshot has none and both getters have bare termination names. I relied on the account's cited upstream `Get_Components` visibility and target-set construction where those files were unavailable locally. No external source fetch was performed.
* The reviewed `Might_Be_Main` and `Check_Ceiling_Protocol` branches issue the ceiling comparison by target for an eligible caller. Main alone can reach this one target. The successful `Error_Msg_Proof` branch omits failing-check details. The #511 long-identifier reports preserve full logical names and use `pkg_unit.ads` and `pkg_unit.adb`. This agrees with `Silver_Application_Report_Metadata.Routine_Prefix` and the 64-byte physical stem policy. I used retained reports only to corroborate producer shapes.

## Independent arithmetic

I enumerated package length P and procedure call count C, maximizing ordinary writable states K by flooring the remaining budget divided by nine. This reverses the K/C order in `tests/test_capacity.py`. The ordinary product reaches 183,254,400 at both (P,K,C) = (20,220,1008) and (21,219,1010). With the mandatory shell and a one-byte object, K = floor((3964 − 5P − 2C)/9). The unique maximum of (K + 7) C (768 + 2P) is **173,107,880** at (13,213,991). The ordinary, no-effect and Image prefix maxima are 11,899,384, 57,822 and 104,832. I independently reconstructed the 1,360-byte ceiling and 526-byte hidden schema from the #508 counter records with maximal fields and the documented stripped name payloads.

| Contribution | Projected bytes |
| --- | ---: |
| Recomputed #445 terms excluding hidden schema | 80,787,515 |
| New hidden schema and file prefixes | 173,107,880 |
| Receiver names | 2,105,344 |
| Operation qualifiers | 1,315,840 |
| Singleton metadata | 81,920 |
| Main ceiling | 6,144 |
| Initialization roots | 1,437,754 |
| Signed initialization | 232,218 |
| Receiver flow | 6,251,904 |
| **Total** | **265,326,519** |

The receiver name, qualifier and field-prefix products follow respectively from 4(P+O)+2C, 4O+32A and 5P+7D each fitting the shared source length, with O the object length, A the operation count and D the field count. The 268,435,456-byte domain leaves **3,108,937 bytes**. Two applications plus four runtime domains give **531,701,614** aggregate projected bytes. `Silver_Report_Projection.Start_Value` replaces only immediate top-level flow/proof record `check_tree` values. The bound excludes raw size and peak process storage.

## Nonblocking correction

`docs/protected-objects-report-capacity.md` lines 262–264 should distinguish two buffers. The application driver reuses `Silver_Report_Storage.Bytes` for the package and Main (`src/silver.adb` lines 255, 364 and 402). `Silver_Libraries.Check_Proof_Evidence` reuses a separate local 262,144-byte `Report` for the four runtime units (`src/silver_libraries.adb` lines 42–66). No allocation, policy or arithmetic change is needed. The opening and final paragraphs still describe implementation and tests prospectively. The candidate already contains `test_protected_report_envelope` and `test_dense_protected_bundle_at_combined_source_limit`, including repeated calls, a same-named wrapper, unused getter, long names and the combined 4,096/4,097 boundary.

## Review record

Observed on Linux x86_64 on 2026-12-13 from 01:27:38 to 01:33:25 UTC, about six minutes. The lead selected GPT-6.3 Astra Max. The live catalog confirmed availability of GPT-6.3 Astra and GPT-6.2 Sol. Independent runtime model, effort, token and billing telemetry were unavailable. This was local source inspection and arithmetic with inherited CPU affinity 0–7 and no managed workers, tests, builds, proof runs, network access or Git changes. No edits were made outside this scratch review.
