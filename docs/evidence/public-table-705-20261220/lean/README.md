# Trivia changes and the production procedure table

[The transport theorem](Gaps.lean) allows independent changes to the
gaps before every token and after the last token of the [four #702
templates](../../declaration-702-20261220/lean/README.md). Keep the
**actual lexeme bytes** fixed. Each gap must scan as trivia up to the
next token, the token boundary must remain valid, and the file must
satisfy the ASCII alphabet check. The edited file need not be accepted
as a premise. An unterminated comment that swallows the next token or a
deleted separator joining two words violates these local conditions.

For token i, `move` proves that its first byte shifts by the change in
the sum of gap lengths through i. The equation uses addition on both
sides so shrinking a gap works too. Counts and original slices agree
byte for byte, including case. `transport` proves both reads produce
the same unit owner, ordinal, formal slice and in-out mode with the two
adjusted defining spans. It reuses the [#702 lexical derivation](../../declaration-702-20261220/lean/Defining.lean).
An edit still creates a new original. It gives no permission to use the
previous proof report.

## What is connected to production

1. [LayoutLexical](LayoutLexical.lean) proves agreement with the
   [production trivia semantics](../../../../proof/Silver/Lexical.lean#L73-L117)
   and `Compose.fixedAfter`. In particular, production leaves a comment
   terminator for the whitespace step. The remaining suffix is the same.
   [NameSlots](NameSlots.lean) proves `skipAt` and `nameAfter` recover
   the exact one-based start and exclusive end for all-letter names.
   The theorem covers the four procedure and formal spellings and Small.
2. [Entry](Entry.lean) recovers the IO context and both form headers.
   [Installation.direct](Installation.lean) uses the actual successful
   form selection to rule out the argument form and identify the public
   procedures with the direct pre-begin table. The successful production
   scan entails `Expressions.ValidText`, including the 4,096-byte gate.
3. [PublicTable](PublicTable.lean) reuses the current source checks,
   [worker results](../../../../proof/Silver/ScalarWorkerSingleEndpoint.lean)
   and [physical selector contracts](../../../../proof/Silver/ScalarInitializerSingleSourceAssurance.lean).
   `no_export` needs only those selector contracts and rejection. Both
   form positions must be zero, so the table is empty irrespective of
   any partial header or body. The accepted case retains the chosen
   compilation and its source-assurance theorem.
4. [Installation.install](Installation.lean) starts a successful
   `ProcedureBodyNative.declaration` with an empty prior procedure table
   at the cursor after token 21. It proves that both name spans from
   `Defining.read` occupy the installed table, with procedure 1 owning
   exactly formal 1 in input-output mode. It preserves the type record
   and actual completed effects. `type_end` accounts for array, scalar,
   qualification and Boolean alternatives. The header's failure branches
   eliminate a zero endpoint. The successful body is linked by
   [its current declaration and installation equations](../../../../proof/Silver/ScalarCallProcedureBodyNative.lean#L217-L309).

5. [Small](Small.lean) evaluates both decimal literals with the
   production precedence reader, including the delimiters after trivia.
   It proves the 0 through 9 range, the shift to slot 21 and preservation
   of the empty procedure table. [Dispatch](Dispatch.lean) excludes the
   earlier function, procedure and array choices, proves that the name
   is available and the subtype succeeds. [Bridge.firstChoice](Bridge.lean#L14-L34)
   specializes this result to the actual initial Main cursor.
6. [Walk](Walk.lean) takes the chosen successful compilation's declaration
   path, follows the selected procedure and uses the object step's
   preservation of the table. [Bridge.publicTransport](Bridge.lean#L64-L75)
   puts both public results on the same footing as the isolated
   transport theorem. Each original must independently pass admission
   **and satisfy the remaining dispatch premise**. Each keeps its own
   actual formal type and effects. We prove equality of the selected
   names, owners, mode and slice with adjusted positions. We make no
   equality claim about every effect or computed type across scans.

## Remaining premise

[Remaining](Bridge.lean#L8-L12) quantifies over successors of the initial
step on each input. It requires [follows](Walk.lean#L16-L27) for procedure
and object, followed by the successful begin test. The predicate supplies
no parser state or table values. Acceptance supplies an actual path, so a
vacuous assertion about unreachable successors cannot finish the proof.

To reproduce the gap, specialize `project` in [Bridge](Bridge.lean)
with just the layout and admission proofs. The remaining goal is
`Remaining (natBytes (bytes tail rows))`. Introduce the first step and
unfold `follows`. After the successful subtype, the leading token at slot
22 is procedure. A failed procedure reader can still let the dispatcher
try another alternative. The missing argument must exclude a successful
fallback on this prefix and identify the subsequent object and stop.
The checked [production choices](../../../../proof/Silver/ScalarInitializerMainChoices.lean#L56-L87)
and the isolated token table are separate. The 616 runtime observations
do not discharge this premise for arbitrary gaps.

## Replay

Use the [top-level instructions](../README.md#replay). The [driver](replay.py)
rechecks the two earlier experiments and all ten new modules with
warnings as errors. The [receipt](receipt.txt) includes the project axiom
audit of 209,642 declarations across 1,583 Silver modules. Its only
foundations were `propext`, `Classical.choice` and `Quot.sound`.
The private output links to matching production `.olean`,
`.olean.private` and `.olean.server` files. It uses no intermediate
representation links. See the [retained checks](../retained/README.md)
and [local artifact assumptions](../../../assurance.md#lean-checking-and-iteration).
The import audit is fresh. It uses the existing production build.

The [combined run](receipt.txt) used CPUs 4–7 and four threads, with
one invocation at a time. Two local proofs use one million heartbeats
for elaboration. These settings apply only to the experiment. Earlier
focused development used CPUs 0–2 for the lexical, installation and
walk proofs and 4–7 for header, subtype, dispatch and composition. The
source checker used CPU 3. Earlier pilots diagnosed a missing nested
import directory, conversion and rewriting errors and elaboration
timeouts. The repairs used a recursive import overlay, explicit
conversions and proofs split at reader boundaries. No dependencies or
admission rules in the production proof were edited.
