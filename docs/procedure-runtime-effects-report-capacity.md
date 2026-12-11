# Procedure effects: retained-report capacity

**Validated delivery account, 2026-12-11.** The source-derived envelope below
was independently recomputed and accepted for candidate `582016eece`, including
the joint hidden-write and filename-prefix maxima. Complete native and
Lean/actual-source assurance passed. The [delivery account](procedure-runtime-effects.md#delivery-assurance-and-validation),
[final review](evidence/procedure-runtime-effects-445-20261204/delivery/final-delivery-review.md)
and [producer packet](evidence/procedure-runtime-effects-445-20261204/README.md)
record the exact evidence. The derivation below retains its original design
instructions; the historical attempts remain in the capability record.

 S=4096, shared by all selected units; shared arithmetic/concatenation operator budget is 63. Current independently reviewed #444 individual retained package/Main report envelope is 258,868,079 bytes. The implemented shared buffer is 268,435,456 bytes. The accepted successor bound leaves 4,393,541 bytes under that buffer; the final review covers the listed producer checks and calculation.

## Procedure inventory

The lexical string `procedure b is begin a;end b;` has 29 bytes. It is a valid declaration once an earlier a exists. The shortest nonempty statement is the two-byte zero-formal call. The obligatory proc keyword (9), separators and names (a 1-byte opening and same required closing name), is/begin/end, two semicolons and the shortest body give 29. Do not use the old per-routine 32-byte charge. The complete one-line direct program has 4,084 bytes for 131 distinct procedures (a…z, then successive two-letter identifiers skipping reserved words). The first body is `null;`; all others call `a;`. At 129 procedures it has 4,022 bytes. Thus the existing 128 slots can already fail before the real source boundary. Recompute Max_Procedures as floor(S/29)=141. Functions remain under their existing bound; local functions and procedures together consume at least 29 disjoint source bytes each. A package signature/completion pair is longer; its own Max_Routines may remain floor(S/32). Actual report entity blocks are derived from these two distinct counters. Update proof/Silver/ProcedureBindings.lean and the original SPARK source certificates jointly with the data/semantic meaning.

Keep Max_Formals=S/7; zero formals consume no formal slots. Verify zero slices do not require any capacity in the formal pool and cannot steal an earlier positive span. Larger procedure/signature metadata and accrued state flow change the stack cost of recursive branch/loop contexts. Measure the existing 16MiB deployment stack and established compact/deep 4,096/4,097-byte frontiers on the new binary. Source byte accounting alone does not bound process stack. Do not add a separate call-depth or report-size admission limit in lieu of proof.

## Pinned producer routes

Checked-in immutable producer sources under docs/evidence/bounded-library-packages-416-20261122/report-producer, SPARK revision 42554fc241fcd1fdf08d3a2feccb3f86912acbc0:

- flow-control_flow_graph.adb:6863–6948 obtains contracted/deduced globals and appends one output vertex per Globals.Outputs member; flow-analysis.adb:1844–1984 visits graph vertices and emits at most one ineffective global-output advisory per eligible call-site/target. The private-state charge in the package ledger remains valid. Add at most five source-independent possible runtime globals (the four Silver_IO ghost outputs and Ada.Text_IO.File_System). Reject has only File_System; Input_Is_Valid and acquisition use Global=>null. Silver_IO’s contract has one whole Written_Bytes array, not one explicit formal per cell; the global loop operates on those declared/inferred global IDs. Finite scopes have no other external writable state. Direct/indirect probes corroborate overwrite records for all four ghost globals. The fifth is an intentionally conservative capacity allowance; accepting a fifth message would require a separate actual schema/producer argument.
- flow-analysis.adb:331–365 and 1830–1834 emits `subprogram "NAME" has no effect` once for an applicable graph without effects, using the declared entity. Coverage, actual formal initialization and every emitted safety check remain required. Statement has no effect and no-effect subprogram are distinct message shapes; declaration coverage does not replace schema classification.
- gnat2why-assumptions.adb:109–154 attributes direct-call effects under the caller's Effects and AoRTE (plus any author Post, absent for user units) and a further Post token when the callee owns a postcondition. Put and Put_Line have such a contract, First_Or_Default one Main initializer. Reject and Input_Is_Valid do not. All user and runtime calls together satisfy the existing disjoint two-byte occurrence charge; a callee identifier cannot start at two adjacent bytes, because adjacent identifier characters form one token. Deduplicated per-caller/callee edges ≤ S/2. Add at most two post-bearing IO edges per user routine or Main plus one for acquisition. Closure of ghost effects introduces no extra caller→runtime dependencies for an unwritten direct call.
- docs/report-capacity.md#retained-data-envelope and its For loops/Image extension identify at most two imprecise-image warnings per 16-byte source occurrence, a fixed schema of 535 bytes, one filename and no trace/entity payload. The underlying 1024-byte fixed warnings are already paid in the inherited common envelope. The new package placement is ordinary procedure output only: actual grouping/concatenations and Image consumers retain the same marked translator. A direct Put/Put_Line has no size precondition and accepts an unconstrained String; no new fixed-string assignment/slice/interface check can result in this closed object frame. Image operands use the existing ordinary scalar-input/check ledger once per physical subexpression. Each executable `&` consumes one of the 63 original tokens and uses the existing Main range-check allowance. The two original procedure translations in the retained producer packet each contain the actual signed-32-bit size-12 shape; this is specific corroboration, not universal image source correspondence.

## Successor calculation

Let P be the package name length, K the number of independently mutable package scalar states, C the number of procedure call statements. Keep the previous disjoint source charges 5P+9K+2C ≤ S (package name five times, declaration+direct write to each private state, and callee byte plus statement semicolon). User routine bodies added here do not introduce new state mutation forms. The largest per-report hidden global schema and filename term changes from 179,203,692 to:

    max (K+5) * floor((S-5P-9K)/2) * (768+2P)
       = 183,254,400 at P=21, K=219, C=1010.

This accounts jointly for private and external hidden writes; do not independently add the complete standalone ghost allowance to that same package report. The existing per-state/callee name charge 12,116,878 remains. For up to five external outputs charge an additional 32-byte stable target spelling per (external, call) pair (the longest observed spelling `silver_io.written_count` has 23 bytes); the prospective File_System abstract-state source or lowercase name also fits. For each of at most five extra outputs additionally allow the direct callee name and optional written qualification, whose declaration/call spelling lengths sum to ≤S over call sites. This adds 5*floor(S/2)*32+2*5*S = 368,640.

The separate components, derived from the same original sources, are:

| Successor change to current per-report ledger | Bytes |
| --- | ---: |
| 13 extra routine inventories, coverage, claims, timings at 1024+512+2*256+32*160 each | 93,184 |
| Replace private-only hidden-schema maximum by the joint maximum | 4,050,708 |
| External target names and repeated callee/qualifier names | 368,640 |
| Broader routine filename/entity prefix term 40*floor(S²/(4*5*29)) less old 32-byte term | 108,480 |
| Additional runtime Post tokens, (2*(141+1)+1)*256 | 72,960 |
| One no-effect warning per routine, including name payload: 141*1024+S | 148,480 |
| Separate maximum for no-effect .ads/file+trace prefixes: max 2P*floor((S-5P)/29) | 57,822 |
| Package Image warning filename addition: max 2P*floor((S-5P)/16) | 104,832 |
| Additional conservative allowance for package file/check_file prefix on all 63 possible concatenations: 2*63*floor(S/5) | 103,194 |
| Additional fixed runtime entity/coverage metadata in a procedure-bearing unit (duplicate of part of the old common fixed shape) | 65,536 |
| **Total extra over #444** | **5,173,836** |
| **Combined per report** | **264,041,915** |
| **256 MiB less combined** | **4,393,541** |

The two prefix maxima occur respectively at P=419 and P=416. The old package allowance for ordinary proof/flow record prefixes and fixed schemas remains; additionally charging the 63 package concatenation prefixes does not assume they occupied the old scalar package branch. For a single file, use the old 54,482,432 and add 93,184, 148,480, 72,960, 5*(S/2)*(768+32), 2*5*S, and optionally the independent 65,536 fixed external metadata reserve: 63,095,552 bytes. All values are below the selected whole-unit storage limit.

Review checks include exact producer assignment/call set origins and proof-context applicability, source grammar bounds (including mixed local/package declarations), and the same schema maxima/independent integer maxima in `tests/test_capacity.py`. The accepted derivation needs no allocation, source-limit or worker-policy change. Original raw report and trace files remain complete. The projected-size calculation gives no bound on raw proof-tree size, solver context, stack or elapsed time.
