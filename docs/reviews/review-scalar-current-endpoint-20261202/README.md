# Current scalar-expression endpoint design review — 2026-12-02

The owner-authorized #444 proof-design review used **Claude Fable 5.2, Max**
against `dee88b8234`. Applied settings and the responding model were verified;
the [settings record](settings.json) retains the successful terminal outcome.
The direct Claude CLI used only Read, Glob and Grep. No proof, build, test,
experiment, repository edit or GitHub action was performed by the reviewer.
Worca was not used. This was one reviewer, not a fan-out.

The [prompt](prompt.md) and [unaltered report](report.md) are retained here.
The 762.49-second review inspected 54 files through Read, plus five Glob and
25 Grep calls. It assessed the unfinished draft, not shipped main. Its inference
about permissive source relations is based on constructor inspection; no Lean
counterexample was built.

## Implementing response

We agree with the central requirement. The current existence theorems retain
safe execution and discharged checks but do not yet provide a single original
program and complete check inventory fixed independently of runtime arguments.
The broader safety relation explicitly omits some native control-token and
cursor correspondence. Arbitrary witnesses of that relation need not agree.
The current package prefix also discards the per-routine body/check witnesses.
New literal source checks cannot justify the former endpoint's different
semantic model or tool contract.

[#470](https://github.com/berkeleynerd/silver/issues/470) tracks the required
repair as part of #465 and this same #444 delivery. It is In progress in
milestone 29. The issue is rated medium under the existing material-assurance-gap
definition; it is a completion requirement for draft PR #466 and is not deferred.

1. Retain an anchored native source trace alongside the existing permissive
   `Walk` and `MaskTrace`, including branch/alternative/join and loop boundaries.
   Keep the existing safety lemmas; do not demand uniqueness of arbitrary `Walk`.
2. Preserve the actual declaration path and select Main/local-routine syntax
   and check lists before quantifying over runtime arguments. Runtime stores
   and results remain argument-dependent.
3. Retain every package completion, including uncalled routines, with its
   source body, initializer/output/body/return obligations and actual callable
   successor. Link the final library to that chain.
4. Assemble the original ordered inventory and prove agreement of anchored
   readings on checks and process behavior. Audit the existing String header/
   body-bound obligations explicitly; the review's grep observation alone does
   not establish a missing theorem.
5. Reuse the context-free tool interfaces, generation refinement, bounded-fragment
   completion and compilation guarantees. Establish their current relational
   interpretation and joint mathematical model before migrating root imports,
   authoritative aggregates and assurance claims.

The continuing proof subthreads retain their recorded Astra Max selection.
The native-reader thread completes the String relation first, then owns the
anchored control trace; the Main thread owns the retained declaration path and
argument-independent inventory; the package thread owns the completion chain;
the lead owns the final tool/aggregate composition and reconciliation. Each
supplies focused full-domain checks before the complete checkpoint.

No Oracle amendment, stronger external trust assumption, broader language
feature or new scheduling system is selected. Productive native/source checks
continue under the eight-CPU allocation. The already passing helper/source
results retain their exact narrower scope; this review does not make them a
complete feature assurance result. Final complete validation, regression/Rosetta
reconciliation and independent delivery review remain required.
