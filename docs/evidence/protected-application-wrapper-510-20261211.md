# Application_Basic correspondence — #510

The complete wrapper is modeled in
[ProtectedApplicationBasic](../../proof/Silver/ProtectedApplicationBasic.lean).
It includes protected getter assignments, acquiring procedure calls, ordinary
fallback, and every rejecting path. This record covers a bounded part of
[#510](https://github.com/berkeleynerd/silver/issues/510); the public installation
and complete protected-object assurance remain open.

## Meaning and source

The wrapper copies every represented `Body_Scan` field and retains both outer
application fields. A getter assignment unions the complete read effect,
including direct callees, records the destination write and acquisition, and
checks the target, interval, semicolon progress and body validity. A missing
getter falls through; a positive getter with a failing guard returns invalid.
Procedure resolution is reached only by the original `elsif` branch, and
includes protected operation identifiers and ordinary procedures whose
metadata records acquisition.

[Meaning](../../proof/Silver/ProtectedApplicationBasicMeaning.lean) gives the
complete branch trace for arbitrary represented inputs and callback results.
[Original](../../proof/Silver/ProtectedApplicationBasicOriginal.lean) binds the
getter to `Read_User_Call`'s protected head and ordinary actual readers, the
procedure to its original resolved head and complete native call traversal,
and fallback to the existing `Basic_Body` reading. Accepted getter/procedure
branches retain their exact state/effect results.

[Action](../../proof/Silver/ProtectedApplicationBasicAction.lean) derives the
action specialization from the actual `PackageHeader.catalog`, then connects
accepted results to the existing source-tree composition and physical basic
worker. [Acquisition](../../proof/Silver/ProtectedBasicAcquisition.lean) proves
the ordinary leaf's outer-field preservation. No arbitrary disabled-branch
premise was added to the complete wrapper's contract.

The native fragment is 4,594 bytes, with SHA256
`92662b65e789f10bf182b8a08ab049e0cde8302e75baa1bab051caf66cce0476`. It is
byte-identical between the operation source at `3c7bb7c139` and reader source
at `2f4f8aa0b7`. The complete output Ada files differ:

- Operation bytes: `770556666d215208685c33c1c422802313084862124bdcc22aa328387b10dba8`.
- Current annotated bytes: `884992f44a0acf99a901b629bebc27426c5b815e86fadf07a0d1d2bb28d2540d`.

[Tokens](../../proof/Silver/ProtectedApplicationBasicTokens.lean) checks 48
fixed fragments, at most 125 bytes each, and assembles the exact 149 header
and 644 body tokens. [Candidate](../../proof/Silver/ProtectedApplicationBasicCandidate.lean)
checks declaration extraction from that candidate.
[SourceChecks](../../proof/Silver/ProtectedApplicationBasicSourceChecks.lean)
is the separate complete-file gate; candidate success alone does not establish
that gate.

## Validation

All runs below use native Linux x86-64, one managed worker, one Lean thread,
an 8192 MiB per-process ceiling, and inherited OS affinity. This is focused
validation, not a complete project check or independent kernel replay.

| Scope | Inputs and receipt | Result |
| --- | --- | --- |
| Original wrapper and candidate | Editing `a79b64a944`; identical proof tree at validator `f10323460d`; `20261211T123837-cb8b1ab84469`, CPU 7 | Passed: 6.355 s build; 4.166 s fresh audit; 58,616 declarations. |
| Action caller and affected workers | Editing `c15cf50f80`; identical tracked tree at validator `818ecb2a90`; `20261211T124815-1442734175db`, CPU 6 | Passed: 6.730 s build; 4.534 s fresh audit; 82,314 declarations. |
| Current complete-file source gate | Frozen `2df297f26b` in `protected-read-effects-dev-510`; current `884992…` Ada; `20261211T124058-0cd4fcdfa95b`, CPU 7 | Running as of 12:58 UTC. OutputBodyLines1 passed in 888 s; OutputBodyLines0 is running. The complete source gate and fresh audit remain pending. |

The first two receipts cover their actual operation-byte import scopes. The
third uses the reader's current annotated bytes and only the four new
model/token/candidate/source-check modules. Existing reader files, pins,
caches and untracked `tmp/` are preserved on the separate local validation
branch `validate/protected-application-current-510`.

The action-worker check also covers `90bcfa982d`: procedure worker
correspondence now uses the existing complete `resolve_post` bounds instead
of assuming an ordinary two-part head. Reader repair `84a72e847c` was reused
locally as `d20e0a5567` for Boolean binding qualification. Earlier focused
failures are retained in operation logs 45–54; the final focused runs above
supersede their local proof errors, without changing theorem domains.

## Remaining integration

`ScalarOutputBasicDispatch.ApplicationAction` and
`ScalarWorkerSource.Interpreted.applicationBasic` still describe only the
fallback route. They were not made to claim correspondence with the new full
renderer. The complete wrapper must replace that public worker route together
with its original/physical callback bindings and all affected callers. The
physical ordinary `UserCall` interface currently omits the protected-getter
argument; a source-interpreted getter entry or an extended worker interface
must account for the actual protected call and its ordinary actual readers.

The new action bridge applies to the actual action catalogue. It does not
close ordinary protected-statement composition, completion/installation
migration, complete current-byte source assurance, whole-project validation,
or independent review. Source pin changes alone cannot close those gaps.

The lead owns integration and publication. No merge, issue closure or
feature-completion claim was made. The subthread harness goal is null.
Runtime model/effort and token/cost telemetry are unavailable; repository
policy assigns this design/source-correspondence work to Astra Max. No live
setting change is claimed, and CLI memory was not updated.
