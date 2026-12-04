# Scalar reader source-correspondence design review

Claude Fable 5.2 Max reviewed frozen `d0a103de04` read-only under the owner's
standing proof-design review authorization for #444 / PR #466. The applied
model and effort were verified before submission. Managed run
`20261202T032431-778ca461a787` completed on December 2, 03:43 UTC, after
1,105.090 seconds, using CPU 6. It used 93 Read, 53 Grep and 22 Glob calls;
it ran no proof, test or experiment and wrote nothing to GitHub or the target.

The [unaltered report](report.md) distinguishes observed source facts from design
hypotheses. The [prompt](prompt.md), activation, terminal result and transcript
are retained with their compressed-artifact identities in [manifest.json](manifest.json).
This was a focused design review, not a final implementation or delivery review.

## Implementing response

The lead accepts the central diagnosis: the old expression equations and source
checks describe removed helper functions and do not establish correspondence
for the relocated reader. Changing a source pin or assuming the desired reader
equality would not repair this. This known unfinished integration remains part
of the current delivery and blocks complete Lean assurance.

The implementation follows the proposed separation:

- Retain lexical, reference and lookup proofs behind a source-checked helper
  interface that does not assume any expression-reader equation.
- Connect default reader calls through a full-domain physical reader adapter.
  Derive singleton-cell and inert-mask specializations where actual call sites
  justify them; preserve the general interval-cell, second-mask, flow and read
  effect domains.
- Replace the source calls and semantic leaves of consumers that now pass a
  catalogue or executable context. The Main, package, condition and legacy
  consumer joins remain required together.
- Bind the actual tail/group contracts and flow-binding helper to authoritative
  source tokens, then complete focused checks and the whole-project audit.

The proposed exact adapter signature and the mask-inertness claims remain
design hypotheses until proved against the actual declarations. The reviewer
did not validate generated certificates. A final-source certificate check on
the repaired Ada bytes is running separately; its outcome is not claimed here.
No language restriction, Oracle amendment, source-check exemption or solver
policy change is made by this response.
