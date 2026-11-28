# Actual_Name_Step proof checkpoint, 2026-11-28

The reviewed Ada body and token pin both include a scoped Read_Reference call after the
selector guard. The previous typed step and the scanner omitted it. On `p.x`, positions
1..4 with writable spelling 1..2, Ada returns (4, True) and the previous model returns
(2, False). The previous unqualified identifier and fixed-prefix traversal statements
therefore fail for a package prefix. The repair separates full native stepping, exact
lexical traces and the endpoint guarantees available for a partial syntax reading. Bare
productions supply a no-single-dot fact. An actual payload scan ends at its parsed
endpoint, where a longer reference lies beyond the scanned span.

The first managed ProcedureNameFreeNative check on baseline 74f73768f5 reported the
reserved Lean binder `prefix` in two new proofs and a redundant terminal `rfl` after a
closing rewrite. Rename the binders and remove the redundant tactic, then check the
full-domain scanner and typed interpretation before advancing to grammar callers.

Run 20261128T074307-08cc029856a9 isolated the remaining qualified-success equation. Its
goal was the native guard after rewriting the reference, with the qualifier and extent
already established. Apply `ite_eq_left` directly with those two facts. The next focus
again covers the entire Step/free contracts.

The next focus built the scanner including qualified progress and the bounded fallback.
Native command elaboration then interpreted the new pattern binder `result` as the
existing Command.result constructor. Renaming the three binders exposes the
model/interpretation checks. The scoped reference also has a negative check for its use
in the outer continuation.

The grammar focus then isolated three issues in partial-reading proof scripts. The
qualified validity reader must transport its member endpoint across the dot-token
equality. The syntax case splits must name their actual constructors, and the Character
reference lemma obtains its positive name endpoint directly from lookup order. These
changes preserve the same parser-derived hypotheses. ProcedureNameActualsApart and its
fresh import audit passed in 20261128T075000-6896eb3741ad. The package effects, argument
aliases and callee interpretation form the next focused checkpoint. Individual attempts
and their failure locations are retained in [iterations.json](iterations.json).

The package caller batch passed in 20261128T075113-ffd42ada1f5e. The first
exact-source check reached the new block and could not normalize String.splitOn
on its qualified type spelling. Its decision reduced to neither True nor False.
The revised scoped command stores the package and member as identifiers and
renders the dot directly. It checks their joined spelling against the inherited
local type. The next focus checks the updated typed command before retrying
the original source proposition. [First source log](source-first-log.txt.gz)

The final typed-command check passed in 20261128T080719-eb2f5123f6a8, followed
by its package callers in 20261128T080818-d866dcdc755e. The unchanged Step
source proposition and authoritative Output binding passed in
20261128T080903-db2be51e8e1c. [Final source and artifact hashes](final-recheck.json)
