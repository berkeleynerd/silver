# Can Silver remove the 4,096-byte source limit?

**[Research #623](https://github.com/berkeleynerd/silver/issues/623) · Linux · 2026-12-20**

The [subsequent #684 and #686 results](segmented-positions.md) include
the large-file test and the actual Silver build of the 32-cell example.
The scope and measurements below are those of the original study.

**Keep the current limit. The pinned toolchain blocks removal.**
A program containing only a null Main and extra whitespace already
separates the two problems. We can prove that a recognizer accepts
such a Main with arbitrarily many leading spaces. GNAT still has to assign positions
to the original bytes, including that whitespace. Its present
representation eventually runs out even on a machine with enough RAM.

The next useful test is whether the frontend can read and identify
original text in segments all the way through proof and build.
Require that demonstration before investing in a full compiler rewrite.
A second, independent risk is automatic verification of dense code.
One 3,319-byte application already needed another solver for a simple
increment. No tested size supplies a safe replacement ceiling.

This is the requested blocked research outcome. No production limit,
[language rule](../../language.md#source-and-lexical-rules),
[Oracle guarantee](../../oracle.md) or proof policy changed.
[Evidence and replay](../evidence/source-cap-623-20261220/README.md)
include exact programs, tools, settings and failure diagnostics.

## Which proofs actually changed?

The [inventory](../evidence/source-cap-623-20261220/inventory/README.md)
at `23c14e91a9` identifies 473 of 19,820 named theorems in 257 files
for direct review. Of those, 333 have a candidate in a statement or
premise and 140 only in the proof. The 455 symbolic matches and 18
numeric-only matches include independent value limits. Non-theorems,
implicit references, generated source certificates and transitive
consumers add work. Counting text matches as failed proofs would be
misleading. The two profile constants named `Max_Source_Length`
each set 4,096. The library snapshot constant with that spelling sets
16,384 for an independent purpose. The 20 units with that spelling account for
8,515 proof and 1,545 flow checks in the prior complete run.

The compiled [Lean dependency graph](../evidence/source-cap-623-20261220/inventory/README.md#elaborated-dependencies)
changes the scale of revalidation. Of 308,678 imported project constants,
1,547 named theorems refer directly to `Silver.maxSourceLength` in
their types or proofs. In 1,097 of those cases the symbol never appears
in the theorem's text. With indirect dependencies, 12,046 named
theorems reach the constant. Of the 473 textual candidates, 458 also
belong to the immediate set. Recheck this graph in
dependency order and inspect the first genuine failures before
estimating edits.

In the [isolated Lean experiment](../evidence/source-cap-623-20261220/lean/README.md)
the initial deletion broke one theorem immediately, left 200 blocked
and five without credit in its failed module, and passed 15. Repairing
definitions exposed further consumers. The final comparison of 221
original theorems was 200 unchanged, 13 mechanical edits, four changed
statements and four substantive rewrites with their statements intact.
Nine new theorems passed too. These categories describe source edits.
An unchanged proof can depend on a changed definition. The experiment
covered 21 original modules. Extrapolating its edit rate to all 3,186
modules would ignore how we selected them.

- For the null grammar the proof works by induction over trivia and
  tokens. The [witness](../evidence/source-cap-623-20261220/lean/FiniteWitness.lean)
  constructs longer accepted original text than any prescribed size,
  with successful mathematical discharge. Membership does not invoke a
  solver. The indexed cursor agrees with the grammar.
- Packing three arbitrary nonempty byte lists into exactly their total
  length recovers each list. Keep lexical boundaries even when one unit
  ends in a comment without LF. This proves a layout property for three
  roles. It leaves arbitrary unit counts and the native representation
  open.
- The guarded String grammar needs a value fact. Its unchanged discharge
  proof lost the implication from file length to literal length. A
  successful parse establishes that capacity plus the decoded leading
  and trailing lengths equals 4,096. Counting the three decoded payloads
  therefore checks precisely that the default fits. That preserves
  the old members and leaves trivia uncharged. Using the capacity
  identity repaired range refinement. The existing conservative sum
  stays at 12,288 under 32,767 even for longer source.
- Three untouched sibling grammars still depend on the ceiling. Full
  predicate admission, package and task semantics, automatic native
  discharge, and correspondence to revised SPARK remain unproved.
  No failed declaration was reinserted to obtain a downstream pass.

## Where unchanged tools stop

### Sparse source

[Production controls](../evidence/source-cap-623-20261220/README.md#original-silver-programs)
proved, built and ran at 4,096 bytes. One more space caused rejection
before verification in Main alone and across three files. The shared
[pool and subtraction test](../../src/silver_application_units.ads#L6-L42)
enforce a Silver policy. Removing that test alone leaves the
[driver buffer](../../src/silver.adb#L775-L805), both recognizers,
one-past cursors, table capacities and source proofs behind.

There is a stronger obstruction even if all of those change. As a separate
source-level argument, take the witness Main and prepend enough LF bytes to make the file
exactly 2,147,483,648 bytes. LF is legal whitespace and does not make
a long line. The [GCC 16.1 source analysis](unbounded-source-capacity.md#physical-and-virtual-source-positions)
identifies the signed Integer length conversion in `osint.adb`,
the end pointer and EOF allocation. This length exceeds the largest
representable positive value by one. Equivalently one can use blocks
of short space-only lines to avoid depending on a single huge line.
This is a source argument under the documented [release correspondence
premise](unbounded-frontend-lifetimes.md#reproducible-scope-and-premises).
The checked Lean witness uses spaces. The LF variant follows from the
[lexical rule](../../language.md#source-and-lexical-rules). We did not
allocate a two-GiB file or infer an exact first crash.
The [historical semantic checks](../unbounded-programs.md#pinned-tool-and-inherited-language-limits)
are separate observations. Line tables and other representations may
fail earlier.

For a preceding loaded range of extent e, the next start advances by
4,096 × ceil((e + 1) / 4,096). Physical units, runtime sources and
virtual copies compete for one finite position space in each frontend
invocation. Separately checking file sizes misses alignment and
expansion. Compiling in separate processes still leaves one oversized
Main, cross-unit identities and the final link. Stripping trivia or
substituting a shorter source would break the original-source guarantee.
A larger fixed integer only moves the counterexample.

### Dense source

The [independent measurements](../evidence/source-cap-623-20261220/workload/README.md)
held the checked expression fixed. Adding 64 unrelated procedures
raised the number of solver launches from 2 to 130 while the largest
input changed from 585 to 586 bytes. In contrast, 64 calls feeding the
same value grew the largest input to 72,414 bytes. An ordinary chain
of 64 block functions gave 899 bytes, an expression-body chain 35,772.
Visibility matters even with inlining disabled. These larger trials
were Ada/SPARK. At 256 branches the 70-second observation guard stopped
a 228,183-byte task. That is incomplete evidence. Repeating a size
ladder to 64 KiB would neither clear the representation obstruction nor
prove completion. [#601](../evidence/composition-601-20261218/README.md#measurements)
already exercised wider workloads through 71,651 bytes.

One additional relevant branch changed the task from 105 to 156 tokens.
A fixed expression and operand range alone give no bound on how many
such branches the producer can retain. This refutes an identical-context
argument. No finite sample rules out every upper bound. In all six focused comparisons selecting
only Update left its actual task bytes unchanged. Selecting a routine
is useful for diagnosis but does not remove facts from inside it.

For [the 32-cell case](../evidence/source-cap-623-20261220/workload/README.md#the-concrete-completion-gap-for-635),
`silver check` accepted the source. A fresh experimental GNATprove run
hit CVC5's resource limit on the lower bound of X + 1. Z3 discharged
it. The untouched driver reproduced the result. Peak CVC5 RSS reached
929 MiB and the failed attempt used 18.15 seconds. This was a step
limit, with no evidence of memory exhaustion. An ineffective-assignment
warning remains visible. There is no production build claim for this
case.

The fact needed locally is short. On entry X is in 0 .. 9. Each
conditional assignment selects a value in that same range, and copying
it to a separate cell does not change X. Induction over any finite
number of these steps reestablishes the range. At the last guard X < 9
gives 0 ≤ X ≤ 8, hence 1 ≤ X + 1 ≤ 9. Dropping the guard admits X = 9
as a counterexample. This argument covers the sequential family.
A write through an alias, a shared-state change or a different return
range can invalidate the facts used at the next step.

## What smaller proofs buy

Keep fresh whole-application proof and build. For the
[12-rule comparison](../evidence/source-cap-623-20261220/README.md#a-bounded-result-across-a-call)
splitting a pure function four ways reduced the largest helper task
from 17,041 to 2,526 bytes. The saturating caller grew from 1,748
to 5,749. Total solver bytes fell from 381,728 to 94,301, while elapsed
proof time rose from 3.63 to 4.52 seconds. The dispatcher became the
largest task. The caller can use a declared subtype proved by the
original body. Widening the return to Integer hid the useful range,
even though the implementation kept the mathematical property.
A source-derived fact has to reach the actual producer. Writing an
invisible contract into a replacement body is out of bounds.

Prefer ordinary helpers with precise scalar result types where they
work. Keep the proposed private-helper study ahead of multi-package
work. The [two-room scripts](local-command.md#capacity-decision) used
1,952 and 3,258 bytes and the [interactive game](../local-input.md)
fits. The prior two-session chat and pickup functions model rules,
without live transport. The [procedure-call reconstruction](../evidence/source-cap-623-20261220/README.md#procedure-argument-cost)
isolates an admission cost that grows with nesting and writable
arguments even when bytes are fixed. Neither that result nor this
split justifies a production repair or proof cache now.

For every call, derive the input domain, result, initialization, reads,
writes, aliases, exceptions and observable effects from the permitted
declarations, executable paths and verified library contracts. Check
the callee on its whole domain and the caller at each actual. Join
branches with only facts valid on every incoming path. Invalidate
facts affected by writes, copy-back and possible interference. For
protected operations prove invariant preservation at each atomic
transition. Include entry barriers, queues, elaboration, worker
initialization, periodic releases and allowed environment outcomes.
Induction over executions and finite acyclic declarations is useful
only once these local rules correspond to the real SPARK source.

The [current external contract](../../proof/Silver/Current.lean#L241-L267)
assumes generation and solver completion. A finite list of individually
[bounded checks](../../proof/Silver/PredicateChecks.lean#L34-L38)
can have any length. Refinement of each generated check to a schema
does not imply generation of every required check. Bind original unit,
span, owner, rule and occurrence to generated checks and their complete
split trees. Record static elimination arguments, trivial leaves,
failed attempts and successful alternatives. Check coverage in both
directions and every dependency before trusting a result. A removed
caller check and a count-preserving duplicate both failed the
[coverage audit](../evidence/source-cap-623-20261220/README.md#coverage-and-challenges).

Use the 32-cell lower bound for [#635](https://github.com/berkeleynerd/silver/issues/635).
It exhibits dependence on **automatic completion**. The evidence
shows no invalid successful answer or missing obligation there.
A checked certificate could reduce trust in a successful answer
but would still require a producer. Test a terminating endpoint
procedure and an independently checked translation on this exact
obligation before considering infrastructure changes. No certificate
path was implemented or credited.

[Rattle's crate workflow](https://github.com/berkeleynerd/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md)
separates specifications, tactics and proofs, and can recheck backend
proofs with AnTT. Its [guide](https://github.com/berkeleynerd/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md#what-is-missing)
reports incomplete proof generation and step limits on large functions
and crates. Reuse the idea of checking an interface separately from
its consumers. Silver requires automatically derived facts, full
coverage and successful proof of every admitted program. Manual
application proofs and an unproved build path cannot supply that.

## Candidate design and what would falsify it

Use input-sized sequences in the mathematical model and bounded
local windows in the implementation. A contiguous copy solves padding
but still needs one representable allocation. The
[native cursor](../evidence/source-cap-623-20261220/README.md#native-cursor)
supplies one verified step within a window. At a boundary maintain
the invariant that consumed bytes, unread window bytes and the
unfetched suffix concatenate to the original unit. Taking the next
byte moves one element from unread to consumed. Refilling an empty
window moves a nonempty prefix from the suffix without changing the
concatenation. The number of unread plus unfetched bytes decreases
on consumption, and an empty window cannot be refilled twice without
consumption. An empty read must distinguish EOF from an error.
This gives a finite traversal argument under progress of external
reads. It leaves actual refill code and its correspondence open.

Use a unit identity plus a variable-length block ordinal and local
offset for spans, diagnostics and proof occurrences. A fixed count
of blocks would recreate a byte limit. Preserve original bytes across
every pass. Carry comment, word, quoting, numeral and line-ending
state across windows and finalize tokens separately at each unit EOF.
Spill immutable originals and index blocks if necessary. Compare
selected files byte for byte again before proof, build and publication.
Verify storage ownership, short reads, failed writes, seeks, cleanup
and concurrent change detection. Under the existing trusted file
assumptions no hash alone replaces those comparisons.

**First falsification test.** Trace the length conversion and shared
source pointer in the actual GNAT and GNAT2Why reader paths for a
null Main. Require a segmented reader to carry distinct byte locations
past the signed boundary through diagnostics, translation, ALI and
build, with the identical original file and a changed-byte control.
Exercise a token split at a window edge, an EOF comment at a unit edge,
a virtual source and a second unit. Use an arithmetic model for large
offsets before any guarded large I/O test. A reader that reconstructs a
single Integer-indexed buffer or truncates a downstream location fails.
No such verified path was identified in the pins. This is a research
recommendation for #89 and #91. It does not select a toolchain change.

### Limits that must be separated

| Limit | Cause and scope | Consequence |
| --- | --- | --- |
| 4,096 original bytes | Temporary Silver application policy, including trivia across all three roles | Eliminate only after the complete argument. A per-file allowance fails the same test. |
| 63 arithmetic or concatenation operators across the application and 64 leaves per applicable expression | [Silver proof-work policies](../../language.md#L2050-L2060) | Comparisons and Boolean leaves are excluded from that operator count. Deep parentheses, calls and branches can still grow. Justify any surviving restrictions independently in #92. |
| Bindings, arrays, effects and stack | [Output tables](../../src/silver_output_profile.ads#L16-L23), [formals](../../src/silver_procedure_bindings.ads#L15-L16), [package tables](../../src/silver_package_bindings.ads#L14-L20) and [components](../../language.md#L1682-L1685) currently rely on text size | Grow by actual counts. Replace depth-dependent recursion with explicit work storage where needed. Preserve alias, range, loop and task invariants. Acyclic calls can still have arbitrarily many levels. |
| Runtime values | Ada subtype arithmetic and array indices, separate Silver String, argument, output and [line input](../local-input.md#reader-and-caller) contracts | Preserve payload domains. Compute intermediate lengths from the actual operands and execution paths. Enlarging them belongs to #93. |
| Identifiers and exponents | [Pinned scanner evidence](../unbounded-programs.md#pinned-tool-and-inherited-language-limits) concerns individual names and numeric spellings | Reconcile every consumer and error path. The tested name buffer and exponent diagnostics do not justify an aggregate byte limit. |
| Reports, paths and command text | [Projection storage](../../src/silver_report_reader.ads#L12-L16), [report limits](../../src/silver_library_reports.ads#L20-L21) and [platform interface](../../src/silver_platform.ads#L9-L29) | Reading the raw stream to EOF leaves bounded projected bytes, offsets and metadata. Prove exact retention of required fields and account separately for file and process interfaces. |
| Physical resources | RAM, disk, CPU time and operating-system failures | Record the observed outcome and withhold incomplete evidence. A deterministic representation failure remains a tool defect or constraint, even with ample resources. |

## What survives from the deferred capacity study?

Keep [R92](https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/evidence/retained-providers-auxiliaries-round92-20261024/README.md)
at its reviewed scope. Its conditional results require matching producer
source, configuration, representation and object lifetimes. A new reader,
proof producer or invocation must reestablish those hypotheses or
replace the proof. No complete unchanged-tool bound follows here.
The following are unresolved dependencies of #90 and #91. None of
these deferred issues was restarted.

| Area | Reusable evidence and limit | Smallest remaining test or proof |
| --- | --- | --- |
| [#201](https://github.com/berkeleynerd/silver/issues/201) native compilation | Reuse the physical and virtual range recurrence for matching readers and the R92 lower-bound-one provider argument only under its initializer and selector premises. Whitespace still consumes locations. Dense bodies add names, nodes, copies, types, emitted data, stack frames and symbols. Independent units can share metadata or exceed linker ranges together. | First resolve the single-file pointer witness. For a surviving backend trace a selected executable call, its temporaries and metadata through code emission, binding and link. Cover simultaneous backing storage and allocation growth. A different frontend invalidates old source attachments. The [two large Strings](unbounded-frontend-lifetimes.md) concern expanded payloads only. |
| [#202](https://github.com/berkeleynerd/silver/issues/202) proof construction | R92 relates a populated intermediate prefix and its auxiliaries to serialized consumers under conditional producer premises. It does not bound all imports, overload attempts, cloning, transformations or discarded terms. Even sparse inputs have locations and diagnostics. Dense joins and shared state affect actual tasks. | Trace the 32-cell lower bound from original occurrence through typing, splitting and fallback, including temporary identifiers, failed attempts and storage retained across units. Derive a complete local projection and show how the producer will use it. A small final formula cannot establish those lifetimes. |
| [#212](https://github.com/berkeleynerd/silver/issues/212) reports and configuration | R92's parsed GPR baseline covers specific tables and runtime deltas. It leaves global names, configuration discovery, GPR2 and complete report joins open. Long paths or many lines increase metadata even with few checks. Dense programs add owners, calls and diagnostics across reports. | Bind one real project, runtime set and command through configuration, ALIs and all expected reports. Prove coverage of warning, counter, span, overflow, truncation and failure paths. Streaming removes the need for a complete raw buffer only if retained fields, counters and dependencies also scale. |

### Production work if selected

These are relative engineering costs. The measured proof slice is too
narrow to forecast a credible delivery date. Work remains unselected.

| Order | Scope and cost | Exit condition |
| --- | --- | --- |
| #88 | Medium, outcomes and identity | Preserve separate rejection, failed proof, mixed failures, exhausted resources and tool errors. Never publish an unverified build or make membership depend on solver success. |
| #89 | High, SPARK storage and traversal | Establish the window invariant in the real reader, scanner, tables and report path. Cover malformed inputs, stack depth and every unit boundary while retaining the public policy. |
| #90 | High, proof generalization | Extend the checked subset in dependency order to every grammar and composition. Rebind original declarations, generated source and report certificates to changed implementations. Prove correspondence and coverage, including eliminations and automatic discharge. |
| #91 | Highest uncertainty, external representation and completion | Resolve the pointer and task witnesses. Close or replace the exact retained-tool dependencies above for the chosen pins. Failure here blocks #92. |
| #92 | High, integrated removal | Only after #88–#91, change the admission, catalogue, examples and implementation together. Check that no table, offset, per-file or work budget silently restores the source cap. |
| #94 | High, independent validation | Reconcile fresh original-source proof and build with all expected obligations, complete native and Lean assurance, regression and an independent review of the actual production change. |

The supported decision today is to stop before production removal. The
remaining uncertainty concerns a different representation and complete
verification of the resulting language. Neither a fixed increase nor a
mode in which some valid programs remain unproved meets the owner's goal.
