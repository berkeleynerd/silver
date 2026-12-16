# Independent review of static task reporting and native evidence

I reviewed #550 in draft PR #553 at
`f056676e4f1abb454704f6f81448a7e2d4e348be` against
`6e7b4512df3d2621570aa5b508d4322ddec6cfda`, reading the pinned Git objects
in `tmp/static-ali-418`. The findings below apply to that revision. I sent
them to the lead during review. I did not review any subsequent repairs.

**Disposition.** I found no blocking defect in the native driver, task ALI
and report policy or separation of the finite route. The independent Python
audit needs corrections for admitted inputs and malformed evidence. A separate
depth concern warrants a focused producer check. This review leaves #550 open.

## Findings in the independent audit

1. **Legal procedure names can fail the acquisition check.**
   `scripts/check_evidence.py:1109–1112` compares the Why short name with
   the raw selected Ada operation. For example, `Check` is allowed by
   `language.md:286–297`. The producer escapes the short name to `check__`
   while retaining the qualified identity in the module, e.g.
   `P__oT__check___program_fun`. Apply the pinned keyword mapping to the
   short name and keep the full module comparison. A focused case can rename
   the guarded procedure in the single-worker example. See
   `why-keywords.adb:32–108`, `gnat2why-util.adb:466–475,1594–1595`,
   `why-inter.adb:1410,1490–1510` and `why-atree-modules.adb:135–146`.
2. **A legal line break can fail the scalar location check.**
   `scripts/check_evidence.py:1046` always equates the location label line
   with the GP_Check line. In the pair example, move the plus sign and
   following operand of the guarded increment onto the next line. The
   location label can identify the first operand via `Safe_First_Sloc` and
   the arithmetic check can identify the operator. Keep exact worker
   equality. For scalar checks validate the same physical file, an in-owner
   start line no later than the check and the exact GP_Check coordinates
   against the report. See `why-gen-expr.adb:682–706,1956–1976,5306–5323,5347–5355`,
   `vc_kinds.ads:1183–1188` and `spark_util.adb:6941–6944`.
3. **A substituted assumption passes the ceiling assertion test.**
   `scripts/check_evidence.py:1090,1094–1097` checks the annotated child
   of a W_ASSERT without checking its kind. Replacing its fifth element
   with 2 (EW_Assume), or removing that element, leaves this test satisfied.
   Require an integer 1 (EW_Check) on the annotated assertion. Also require
   an actual integer 1 for the false postcondition's W_LITERAL payload,
   since Python accepts a JSON boolean true as equal to 1. The pair output
   distinguishes an unlabelled kind 2 invariant from the kind 1 ceiling.
   See `why-sinfo.ads:829,846` and
   `gnat2why-subprograms.adb:838–844,6397,6435–6440`.
4. **The two ALI checks differ on malformed rows.**
   `scripts/check_evidence.py:990–1015` counts well-formed selected D rows,
   so a second malformed D row for the same spec is invisible. A three-field
   U row can satisfy the slice comparison. The audit omits the native
   4,112-byte release bound, header ordering and per-worker direct-call
   precedence over the lock. Bring those checks into agreement with
   `src/silver_static_task_evidence.adb:146–183,247–260`. Preserve the shared
   selected D checksum comparison across Main and package. The U checksum
   can reflect dependencies and need not equal a source D checksum.
5. **Work-order depth needs a producer check.**
   `scripts/check_evidence.py:497` uses recursive JSON decoding before the
   iterative tree walk. Within the 4,096-byte bound a private Boolean B can
   be assigned B followed by 550 repetitions of ` or B`, retaining the
   guarded arithmetic check in the same procedure. The admitted Boolean
   grammar (`language.md:1789–1796`) and EW_Prog construction suggest that
   nested W_CALL nodes and their argument arrays could exceed the default
   Python recursion limit. Verify the emitted depth and decoding on this
   focused case. See `gnat2why-expr.adb:19105,24570–24610` and
   `why-gen-expr.adb:4764–4806`. This is a source-derived risk, with no
   observed producer failure in this review.

The producer references above use the archived SPARK source at
`42554fc241fcd1fdf08d3a2feccb3f86912acbc0` in
`docs/evidence/unbounded-programs/frontend-representation-20261017/toolchain/raw-evidence.tar.gz`.
The name and location cases follow from that source. I did not execute
those variants or mutations. The malformed cases concern independent audit
coverage. I found no evidence the real producer emitted such mutations.

Two smaller harness issues affect future checks. In
`tests/test_static_task_execution.py:26`, a logical package name longer than
64 bytes would be replaced by the physical stem `pkg_unit` in the audit
argument. The four current short examples avoid this. The comment in
`tests/static_task_report_probe.adb:11–12` should distinguish the driver's
ALI and .spark checks from the separate Python Why and SARIF audit.

## Native review and evidence

* **Routing and job identity.** `src/silver.adb:825–850` gives the finite
  reader precedence. Only a successful nonempty task inspection enters
  the task route. The driver retains the selected source copies, project
  and Ravenscar sequential configuration. It gates build and success on the
  application, ALI and four runtime reports and checks the source and job
  snapshots across proof and build. The task branch at lines 643–654 uses
  the task ALIs and needs no ceiling witness for the null Main.
* **Owners, effects and claims.** The task metadata checks physical locations,
  names, target ordinals, counts, coverage and exclusion of ordinary routines.
  `src/silver_static_task_reports.ads:52–78` requires distinct workers,
  singleton and package AoRTE, Main Effects and the selected action claims.
  The protected assumption pass checks the required predicates for worker
  references, with Direct_Target resolving each callee to the bound operation.
  The advisory output I inspected had an INEFFECTIVE unused assignment.
  Only that action's Effects claim was withheld, and the worker retained
  its dependencies. Both null and checkpoint examples lacked action work
  orders, consistent with elimination of scalar checks.
* **Obligations and finite isolation.**
  `src/silver_library_reports.adb:1041–1079,2056–2076,2287–2344,2616–2641,2665–2694,2820–2906,2986–3004,3060–3077,6933–6988`
  retains finite identifiers and witness bounds. Each worker needs a separate
  ceiling and nontermination result, including when two workers share one
  operation. Native checks validate emitted scalar results. Python supplies
  the separate comparison with Why. These conclusions rely on the documented
  faithful producer and stable private regular files. Source semantics and
  the runtime assumptions separately address activation and progress.
* **Capacity.** I checked the projected .spark bound in
  `docs/evidence/static-tasks-547-20261215/capacity.md`. The application
  components sum to 86,946,959 bytes, below the 268,435,456-byte buffer.
  Reports are consumed sequentially. The conservative six-file projection
  is 174,942,494 bytes. The declaration inequalities give selected ALI words
  of at most 1,326 and 997 bytes, below 4,112. Work-order names longer
  than 54 bytes use the first 20 lowercase SHA-1 hex digits, a hyphen and
  the last 33 bytes, matching `gnat2why-driver.adb:316–345`. Host path
  capacity remains an external assumption. These calculations do not
  establish whole-process stack or JSON depth bounds.

I inspected existing production outputs for pair, shared, single, checkpoint,
null and advisory cases, the changed policies and test sources. The lead
reported 62/62 controls, 82/82 evidence checks, 68/68 protected reports
and four bounded executions. I ran no tests, builds, proofs or evidence
audits. I make no claim of proof completion. The ongoing Lean bridges and
later revisions were outside this read-only assignment on guest CPU 5.

The lead selected GPT-6.3 Astra at Max effort. Runtime confirmation of the
model and effort, token totals and cost were unavailable.
The measured interval on 2026-12-15 was 02:48:56 to 02:57:29 UTC
(513 seconds from first workspace read to report creation).
