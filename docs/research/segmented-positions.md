# Can Silver carry segmented originals through proof and build?

[Source-cap study](source-cap.md) ·
[Experiments and independent review](../evidence/segmented-positions-20261220/README.md) ·
[Decision #687](https://github.com/berkeleynerd/silver/issues/687) · 2026-12-20

**Silver can count past 2³¹ in a prototype. The installed proof and build
path cannot handle every finite original.** In the simplest counterexample,
an otherwise empty Main contains extra whitespace on short lines. With
2,147,483,648 original bytes, GPRbuild fails converting its length to a
signed Integer before proof. More solver memory cannot help that conversion.
Keep the [4,096-byte production rule](../../language.md#source-and-lexical-rules)
until a replacement is justified for the whole language.

## What failed and what worked

[Issue #684](https://github.com/berkeleynerd/silver/issues/684) followed
one location through four distinct representations.

1. **Silver's own position.** The [Lean model](../evidence/segmented-positions-20261220/lean/README.md)
   represents the origin, a natural block number and the offset in the
   block. It preserves the sequence, byte positions and EOF across
   different short reads. A fixed inclusive interval of codes from lo to
   hi has only hi − lo + 1 elements. A file of n bytes needs n + 1
   distinct positions including EOF. Even renumbering cannot fit n
   greater than hi − lo.
2. **Native traversal.** A [verified SPARK prototype](../evidence/segmented-positions-20261220/native/README.md)
   passes the boundary with a chain of carry cells and a bounded window.
   It rejects bad read events, retains terminal status and detects the
   changed byte in the test. It depends on allocation and an external
   supply of bytes. File selection, scanner state, efficient retained
   spans and correspondence to the Lean model remain separate work.
3. **External frontends.** Both ordinary discovery and Silver-style
   indexed naming [hit the same conversion](../evidence/segmented-positions-20261220/paired/README.md#a-reproducible-stop-before-proof).
   Bypassing discovery for diagnosis exposed inverted bounds in GNAT
   and GNAT2Why. Three direct invocations were stopped under guards.
   The reproducible project failure, the [source analysis](../evidence/segmented-positions-20261220/trace/README.md)
   and the finite-code proof establish an obstruction without relying
   on a timeout. They establish no largest safe size. Earlier sources,
   alignment, virtual copies, sentinels, lookahead and table growth can
   consume headroom first. A separate line-length test fails with only
   32,766 expanded columns on one line.
4. **Downstream consumers.** Two generic instances can refer to the same
   physical expression. Conversely, two different additions on one line
   can [share a backend label](../evidence/segmented-positions-20261220/paired/README.md#two-checked-locations-can-share-one-backend-label).
   The actual Silver proof reports kept both sites. The source bytes
   and occurrence chain must stay available independently of an ALI
   checksum or a backend column. No current proof loss was observed.
   The protected-site decoder also needs attention before allowing six
   digits of line number. The external tools preserved line 100,000 in
   the control. Silver's five-digit [decoder](../../src/silver_library_reports.adb#L1330-L1366)
   returns zero there.

## Why smaller proof tasks still matter

[Issue #686](https://github.com/berkeleynerd/silver/issues/686) followed
the two bounds of X + 1 in the [32-cell example](../evidence/segmented-positions-20261220/endpoint/README.md).
[The actual Silver build](../evidence/segmented-positions-20261220/README.md#three-silver-builds)
proved all 67 checks. One leaf needed Z3 after CVC5 reached its step
limit. Keeping the unsuccessful attempt shows why counting successful
solvers alone understates the cost.

A [terminating producer and checker](../evidence/segmented-positions-20261220/endpoint/lean/README.md)
establish both bounds for any finite number of these joins. Each
assignment selects a value in 0 .. 9. The last guard refines X to
0 .. 8. Replay verifies one range per join and both endpoints. Checking
any supplied certificate for soundness and proving that the producer
always supplies one are separate results. Both hold in this model.
The result leaves extraction from actual programs, all other constructs,
translation and automatic completion of the real tool path open.

The [component comparison](../evidence/segmented-positions-20261220/components/README.md)
found a way to keep one caller's four solver tasks small across one,
four and eight layers. Root's ALI still named every transitive spec.
A wrong guard in the last layer left Root's tasks identical. Only
whole-project analysis exposed the failing range check. Keep fresh
whole-program verification. These measurements support explicit scalar
result subtypes and the existing [private-helper priority](../../roadmap.md#language-candidates).
They supply no reason to add a proof cache, weaken call coverage or
replace the production solver portfolio.

## What the next decision changes

**Decision recorded on 2026-12-20.** The [owner selected the first route](../session-memory.md#2026-12-20--remove-the-silver-byte-ceiling-within-proven-tool-limits).
[#689](https://github.com/berkeleynerd/silver/issues/689) takes up the
Main case. The comparison below records the alternatives as reviewed.

The [October tool decision](../session-memory.md#2026-10-17--retained-tool-capacity-direction-adopted)
allows demonstrated tool constraints. The [December objective](https://github.com/berkeleynerd/silver/blob/a8adec798176703a9579b7bdfdad5cbb67f42cae/docs/unbounded-programs.md#eliminating-the-source-cap)
calls for arbitrary finite originals. The two requirements diverge on
one application with one unit, before adding any game logic. With the
current one- or three-file language, even a proven per-file tool bound
implies a finite aggregate domain. It would be misleading to call that
unrestricted source support.

**Recommendation for [#687](https://github.com/berkeleynerd/silver/issues/687).**
For the multiplayer roadmap, keep GNAT and GNATprove and first target
eliminating Silver's own arbitrary byte budget within proven tool
capacity. This narrower outcome needs owner judgment. It would require
revisiting a small part of the deferred capacity work. No new byte
threshold follows from these experiments.

The first test for that route would use one ordinary Main with a real
range obligation. Start from exact source and configuration, including
runtime files. Separate increasing trivia from increasing executable
work. For each actual process, account for all loaded ranges, generated
nodes and identifiers, temporary allocations, proof leaves, diagnostics,
reports, object and link inputs. Test the derived predictions against
recorded successes and failures, including loss of a required endpoint.
Distinguish a necessary condition from a sufficient admission rule.
Stop at the first unproved dependency and assess the cost before
generalizing. The [#623 dependency inventory](source-cap.md#what-survives-from-the-deferred-capacity-study)
identifies which parts of #201, #202 and #212 this touches. The complete
#119 investigation remains deferred.

If arbitrary finite originals are essential, a different application
pipeline is required. The [public alternatives inspected](../evidence/segmented-positions-20261220/trace/README.md#public-alternatives-checked)
retain the reader limit. A maintained upstream solution would need to
change project discovery, both frontends and downstream consumers.
A Silver-owned path would need a verified SPARK implementation and
Lean correspondence through proof and executable generation, with all
required checks automatically discharged. A verified internal representation
can be part of that compiler. Passing the original to the same limited
reader still fails. Passing a shortened replacement to prove and build
as if it were the original violates [source identity](../assurance.md#source-identity-and-automatic-program-verification).

For that larger direction, require a demonstration on the same null
Main, including distinct original positions across 2³¹, proof, diagnostics
and executable generation. Add one actual range check and a changed-byte
control before considering broader work. A wider fixed position moves
the counterexample. Neither an unverified fork nor an interpreter alone
delivers the existing verified compilation contract.

Both routes preserve the [Oracle](../../oracle.md). Neither production
work nor a new tool, external commitment or change to #93 is selected.
The [production sequence](../../roadmap.md#unbounded-programs) still
requires the complete language argument and independent validation.
