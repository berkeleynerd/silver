# Closing source and assurance evidence review for #444 and #470

**Reviewed source** `d5ad252c3851d2ce365a5aadc0e496d0b2e4a96f` on
Linux x86-64. The prior independently reviewed transport integrated at
`dc4f3435ee`. From that commit through the reviewed source,
`proof/Silver/PredicateSourceBridge.lean` is the only changed proof or
native source. This review covers the closing delta, managed evidence,
current source endpoints and their stated assumptions. The regression and
Rosetta dispositions belong to the separate delivery review.

## Predicate source repair

The donor `6145cb31c3623a0ba1d024719961e65531e86829` and integrated
`d5ad252c38` have the same bridge blob,
`c78f3dfe059f0dd85afff1a3c2bf63303df67402`. I compared the before and
after text and confirmed that the intervening comment closer and second
documentation-comment opener were replaced by a paragraph break. Every
declaration and proof body is byte-identical. The two paragraphs now
attach to the definition of `Predicate.SourceBridge.InterpretedSource`.
Its statement continues to describe a conditional interpretation of the
retained predicate model.

Complete attempt `20261203T153939-82d8e6363584` failed at the adjacent
doc comments and ended before an axiom audit. After the repair,
`20261203T154626-cc1d64e6219b` passed on the corrected module and its two
direct callers `Silver.PredicateCorrespondence` and
`Silver.ProcedureMetadataSourceBridge`. I searched imports and confirmed
these are the two immediate callers. The focused import audit covered
1,726 modules and 221,549 declarations. Its log digest, 2,626 captured
source digests, two tool digests and 2,518 prepared input digests match the
reviewed checkout.

## Complete Lean and native evidence

Run `20261203T154755-d65493df8f4c` is the successful complete Linux
Lean 4.34.1 check. Its retained evidence identifies scope `complete`,
target `Silver.Audit`, incremental warm-cache mode, two Lake workers, two
Lean process threads, a 24,576 MiB per-process limit and guest CPUs 0–1.
The managed elapsed time was 49.171 seconds, including 16.269 seconds for
the build and 8.697 seconds for the fresh audit. Both phases recorded exit
0. The auditor reported 260,388 declarations and the foundations
`propext`, `Classical.choice` and `Quot.sound`. Its 2,516 distinct
module names equal the complete on-disk production module inventory,
including the public current and historical conditional endpoints.
There was no clean build or independent kernel replay in this run.

I recomputed the retained log digest, all 2,626 captured working-source
digests, both Lean tool digests and all 2,518 prepared-input digests.
Every value matched. The preceding complete failure and focused passes
retain their own run identities and outcomes. The successful complete
check stands on its own.

Warm complete native run `20261202T150232-bff294c5404c` discharged 2,131
flow and 20,193 proof checks across 81 units and 1,407 entities. It
reported zero unproved or justified checks. Each of the 23 proof-tree
nodes with a resource-limited solver attempt also had a valid alternative.
I recomputed all 154 tracked native input SHA-256 values against both
working files and Git blobs at `d5ad252c38`, and all 12 selected physical
delivery tool binaries against the retained comparison. All matched.
The retained comparison records three checkout-dependent generated/settings
differences and one delivery-only Alire index entry for an unselected
package. This is applicability of the original warm native audit on these
compiler inputs.

## Current and retained source endpoints

`Silver.ScalarFunctions.Initializers.CurrentSource.packed` bases its
readers on `PhysicalSource.actualSources`. Acceptance of the native
`Analyze` interpretation on the original representable bundle produces
`ApplicationPackageSourceBridge.Actual.CheckedSource`, correspondence
for the physical library, and a checked execution on a reading of that
same bundle. The actual package gate includes declarations, completions,
Main, statement and call checks. `CurrentSource.Correspondence` pairs
`Predicate.SourceChecks.CheckedSource` with the workers' interpreted
scanner over certified `Source.outputBodyTokens`. The single-file
endpoint likewise returns constructed source correspondence with its
worker-backed reading and tool pipeline. The physical execution/native
contracts, represented storage and external-tool premises stay explicit.

The `ApplicationPackageOriginal.Model` pipeline takes the completion
and Main libraries and reader identities in its supplied `Imports`.
The predicate model's `interpreted_correspondence` requires
`InterpretedSource`. Its `executable_correspondence` also requires
`ExecutableRefinement`. Their model inhabitants and historical complete
audits do not establish those equations for the changed worker family.
The current source and tool claims described above use the physical
endpoints.

## Review attribution

The project selected GPT-6 Astra Max. Codex harness session
`01a23bd2-9997-7ec0-b82b-b5f013a41b26`, closing turn
`01a23c99-4767-7b73-bb5f-d2aa01d23412`, recorded
`gpt-6.2-astra` and effort `max` at 15:50:07.988 UTC on 2026-12-03.
The turn started at 15:50:07.978 UTC. This source/evidence review ran no
proof, build, test or independent kernel replay.

The prior transport review used the same recorded model and effort,
turn `01a23c3b-9b34-7e91-9e1b-17524981370a`, 14:07:49.047–14:10:17.770 UTC.
Its recorded harness duration was 148.724 seconds.

## Closing documentation disposition

I reviewed the populated delivery section in `docs/scalar-expression-calls.md`,
the assurance and trusted-boundary descriptions, root README, language
specification, roadmap, and Rosetta assessment and renderings on the
documentation working tree above `b0a484f79e`. Their current Linux/native,
module, declaration, source and standard-foundation counts match the
underlying evidence. The three archived payloads for `154755` decompress
byte-for-byte to its managed journal, evidence and proof log. The documents
identify the two-worker warm check, fresh axiom audit, failed complete
attempts, and the earlier independently reviewed targets. The public
physical source chain and the premises on the older models are correctly
distinguished. The supported Rosetta identifier is
`scalar-expression-calls`; Function definition adds one mapping and the
other two documented mappings improve their existing samples.

I identified a capability sentence that could have admitted expression-function
definitions in package specifications. The corrected working text states
that package specifications contain function declarations and that a
matching package-body completion may be an expression function. This agrees
with the language rule, the capability matrix and the catalogue. A separate
directional reference in the assurance prose now identifies the physical
endpoint in the immediately following paragraph. I verified both corrections.

I confirmed the successful managed outcomes for final proof-dependent
fixtures `20261203T155436-cce31f307344`, final render
`20261203T160049-e687acc47f95` and final Rosetta fixtures
`20261203T160115-90e6b1ca9f27`. The reported elapsed interval of 73 hours,
35 minutes and 54 seconds follows from the authorization merge at 14:25:41
UTC on November 30 and the last managed test ending at 16:01:34.547340 UTC
on December 3. The separate regression review owns the 874-identity
applicability argument. The remaining delivery bookkeeping includes retaining
both closing review reports at their linked paths.

**Disposition.** No unresolved finding on the final source, applicability
of the native assurance, Lean audit, or scoped delivery wording. I observed
the final 12-file documentation/Rosetta diff above `b0a484f79e` at
16:10:46.148 UTC. The SHA-256 of its `git diff --no-ext-diff --binary`
output over those files was
`80177112b545e44559d61db832e4ed573f00d24873635e19d076c01f8ef013a2`.
The interval from the recorded closing turn start to this observation was
20 minutes, 38.170 seconds, including the wait for the populated wording.
