# Silver language specification

The procedure runtime-effects rules for
[#445](https://github.com/berkeleynerd/silver/issues/445) are supported on the
reviewed implementation in [PR #482](https://github.com/berkeleynerd/silver/pull/482).
The [delivery account](docs/procedure-runtime-effects.md#delivery-assurance-and-validation)
records complete Linux x86-64 native and Lean/actual-source assurance, applicable
regression and application validation, and independent acceptance. The rules
below cover sequential effects in local and package procedures.

The reviewed Linux x86-64 implementation of #417 supports one library-level
protected scalar object in the finite bounded package form. The environment
task calls it directly from Main or through ordinary package procedures.
[Language rules](#library-level-protected-scalar-object) ·
[Delivery record](docs/protected-objects.md#delivery-assurance-and-validation)

[#418](https://github.com/berkeleynerd/silver/issues/418) adds a bounded package
form with one or two persistent workers calling a library-level protected
object. [#419](https://github.com/berkeleynerd/silver/issues/419) lets one
worker wait on a private Boolean component of that object.
[#615](https://github.com/berkeleynerd/silver/issues/615) adds
[scalar worker computation](#scalar-worker-computation) between
receiving a protected value and publishing a result.
The [language rules](#static-tasks-and-persistent-protected-calls) fix
the worker topology and separate finite-prefix safety from scheduling progress.
[Static task execution and evidence](docs/static-tasks.md)

The scalar expression-call, initializer and expression-function rules for
[#444](https://github.com/berkeleynerd/silver/issues/444) are implemented within the
rules below. The repaired Linux x86-64 checkpoint covers both
Main-local and package procedures. Output assignments run in source order.
Each expression reads the current runtime, including earlier output writes.
The source proofs show that
the final runtime equals the one obtained by evaluating all outputs in the
initial frame and then installing their values. This equality carries the
checked range and initialization facts into the body.
[Capability and validation](docs/scalar-expression-calls.md#delivery-assurance-and-validation)
[External-review response](docs/reviews/review-c266f90cd0-gemini-response.md)

The bounded-library-package fragment for [#416](https://github.com/berkeleynerd/silver/issues/416)
is implemented within the rules below. The
[November 30 repaired checkpoint](docs/bounded-library-packages.md#external-review-validation--2026-11-30)
records complete Linux native and Lean/actual-source assurance and independently
accepted regression coverage after the
[external-review response](docs/reviews/review-f6b7e22223/README.md), including the
explicit runtime-filename restriction. The owner authorized delivery through
[PR #424](https://github.com/berkeleynerd/silver/pull/424) on 2026-11-30. Earlier
checkpoints retain their original input scope.

The named constrained Integer-array additions for
[#410](https://github.com/berkeleynerd/silver/issues/410) are supported within the
rules below. The [capability record](docs/named-array-parameters.md#delivery-assurance-and-validation)
links the complete Linux native and Lean/actual-source checkpoints, final
regression coverage, scoped independent reviews, failed attempts and repairs.
Earlier delivery statements retain their historical scope; this later capability
adds named constrained Integer-array types, read-only function/procedure inputs
and static bounds queries without admitting broader array forms.

The named-scalar-arguments extension below has passed complete Linux native
and Lean/actual-source checkpoints under
[#392](https://github.com/berkeleynerd/silver/issues/392). Its
[capability record](docs/named-scalar-arguments.md#delivery-assurance-and-validation)
records the complete regression result, independent closing review, failed
attempts and their repairs. Named scalar arguments are supported within the
rules below.

The scalar-procedure increment below has complete Linux ARM64 proof and
applicable regression validation in [#370](https://github.com/berkeleynerd/silver/issues/370).
Its [delivery account](docs/scalar-procedures.md#delivery-assurance-and-validation)
records complete native and Lean/actual-source assurance, reviewed evidence reuse
and the closing delivery reconciliation for that checkpoint, followed by the
November 16 [#391 repair](docs/evidence/advisory-policy-391-20261116/README.md)
of omitted formal flow advisories and its validation state. The rules preserve full formal domains,
source-written output initialization and the existing source/expression budgets.

The small nonrecursive scalar-function increment is recorded in the
[delivery account](docs/scalar-functions.md#delivery-assurance-and-validation).
Its complete Linux native and Lean/source checkpoints and applicable regression
results passed. The delivery account retains the exact inputs, failed earlier
rounds and final review status. The rules below preserve full formal domains,
including unused functions, and the existing source and expression budgets.

The fixed-size Boolean-array increment is recorded in the
[delivery account](docs/boolean-arrays.md#delivery-assurance-and-validation--2026-11-07).
The Linux native proof/build and complete Lean/source checkpoints passed; the
delivery account carries final runtime applicability and closing review status.
The bounded Boolean-array rules below keep the existing source, expression and
storage budgets; broad arrays, Boolean iteration and `others` aggregates remain
outside this increment.

The bounded String indexing, Character and slice additions have complete
repaired Linux native and Lean assurance after the
[interim external review](docs/interim-review-response-20261105.md).
The [repaired delivery checkpoint](docs/bounded-string-characters.md#repaired-delivery-checkpoint--2026-11-05)
records current evidence and reviewed regression applicability; the earlier
delivery retains its historical inputs and failed attempts. The
[closing delivery review](docs/reviews/review-interim-response-closing-20261105.md)
passed. The owner authorized delivery through
[PR #307](https://github.com/berkeleynerd/silver/pull/307) on 2026-11-06;
the external report remains interim and clears no unexamined scope.

Silver is one evolving language before 1.0. This specification describes the
predicate, path-sensitive and finite-loop language under the [Oracle](oracle.md),
including the context, visibility and association rules validated in the [Names and
Calls checkpoint](docs/names-and-calls.md). The [conditional-statement delivery
record](docs/branches.md) records the completed Linux milestone, building on the
earlier [sequencing checkpoint](docs/statement-sequencing.md). The [For loops and
integers delivery record](docs/for-loops-integers.md) covers immutable Integer
values, scoped loops and standard Integer Image. The [bounded mutable Integer
record](docs/bounded-mutable-integers.md) extends these rules with initialized
mutable objects, object-local static ranges and scalar assignment. The
[division record](docs/integer-division.md) extends shared scalar expressions
with interval-checked `/`, `mod` and `rem`. The
[scalar guard delivery record](docs/scalar-guard-refinement.md#delivery-assurance-and-validation)
records complete Linux native and Lean assurance, reviewed retained regression
results and successful focused repair tests for the flow rules below.
The [fixed-size Integer-array record](docs/fixed-integer-arrays.md) specifies the
bounded array increment and its implementation/validation status.
The [constant-array iteration record](docs/constant-array-iteration.md#delivery-assurance-and-validation)
records complete Linux native and Lean/source assurance for forward/reverse
element iteration over these constant arrays, including existing body compositions.
The [named Integer-subtype delivery record](docs/named-integer-subtypes.md#delivery-assurance-and-validation)
records complete Linux native and Lean/source assurance for static named scalar
ranges, optional narrower scalar object constraints and bounded components of
these fixed arrays. The feature was delivered through
[PR #289](https://github.com/berkeleynerd/silver/pull/289).
The [Boolean scalar delivery](docs/boolean-objects.md#delivery-assurance-and-validation)
records complete Linux native and Lean/actual-source assurance for initialized
Boolean objects, assignment and the logical expressions below, composed with
the existing language.
The [machine-readable
catalogue](catalogue/silver.json), compiler, and this specification must agree. A
discrepancy is a defect to resolve, not an extension of the language. Membership
depends on source bytes, never on prover success.

Inherited meanings are fixed by the checked-in
[Ada 2022 Reference Manual](references/ada/2022/RM-TOC.html) and
[SPARK 16.1 Reference Manual](references/spark/16.1/docs/lrm/source/index.rst).
Silver restricts those languages without adding syntax or changing meaning.
The [roadmap](roadmap.md) describes proposals; it does not admit them.

## Source and lexical rules

A source belongs to the current language exactly when it satisfies all the
following rules and the complete grammar below:

- The complete application contains between 1 and 4096 source bytes inclusive.
  A single-unit program uses that allowance for Main; a bounded-package
  application shares it across its specification, body and Main. Comments and
  whitespace count toward this limit.
- Every byte is printable ASCII (32 through 126), horizontal tab (9), line feed
  (10), or carriage return (13). All other bytes, including vertical tab, form
  feed, NUL, non-ASCII bytes, and a byte-order mark, are excluded everywhere.
- Whitespace consists of space, horizontal tab, line feed, or carriage return.
- Outside a string literal, a comment begins with `--` and continues to carriage return, line feed, or
  end of file. Its contents may contain printable ASCII and horizontal tabs.
- Permitted whitespace and comments may occur before, between, or after tokens.
  A comment extending to end of file consumes the remaining bytes.
- Word tokens compare without ASCII letter case distinctions. They must be
  whole tokens: ASCII letters, decimal digits, and underscore are identifier
  characters and cannot be attached to form a larger identifier. For example,
  `procedureMain`, `Main2`, and `null_` do not match the required words.
- After accounting for whitespace and comments, all tokens must match the
  grammar exactly. Printable bytes are not generally legal executable syntax;
  being in the source alphabet alone does not establish membership.

The pinned Ada frontend must support every line and lexical element fitting
this complete-source bound. Boundary compilation tests exercise that capacity;
Ada's minimum implementation requirements alone do not establish it. See the
[frontend assumptions](docs/trusted-boundary.md#trusted-computing-base).

## Grammar and capabilities

The finite language has a null program, a [local line reader](#bounded-local-line-input)
and two other output-capable shells for static statements and argument-input
statements. The last two share ordered declarations and finite statement sequences.
An output-capable shell need not actually call output. Earlier output, assignment
and branch-selected samples are instances of these shared rules. A separate
bounded package form admits persistent protected calls from static workers.

All programs contain exactly one library-level `procedure Main`, without
parameters or exception handlers, and exactly one `pragma SPARK_Mode (On);` in Main, at
the beginning of its declarative part. The closing name is `Main`, ignoring
ASCII case. Null has no context clause and no declaration after the pragma:

```ada
procedure Main is
   pragma SPARK_Mode (On);
begin
   null;
end Main;
```

The static and argument shells have a `with` clause naming `Silver_IO`. The
argument-input shell also names `Silver_Arguments`. A static shell may import
`Silver_Arguments` for unused procedure bodies without acquiring input. A `with`
clause alone does not select the argument shell. A resolved Main call that
transitively uses a validity query or Reject requires the explicit argument
initializer, even when the call is in a dead arm or an empty loop. An unused
procedure declaration alone does not require that initializer. The bounded-package
form below additionally admits one application specification/body and permits
a package-only Main without I/O. Runtime contexts provide lexical visibility;
resolved operations select report dependencies separately for each physical unit.
These are Silver's current scope rules, not an Ada requirement that every
imported operation be used.
The grammar below uses `L` for a literal, `S` for an assignment's
mutable target, `D` for the original immutable argument binding, and `E` for a String
expression. Initializers, assignment values, comparison operands and output
share that expression grammar.
These are grammar metavariables; authors write ordinary Ada source.

### Bounded local line input

The sole context `with Silver_IO.Input;` selects a separate sequential
form of Main. Its child package provides a line reader and makes the
parent visible for replies. [Lantern Tower](samples/lantern_tower.adb)
uses the following pattern to distinguish a whole command from a prefix.

```ada
with Silver_IO.Input;
procedure Main is
   pragma SPARK_Mode (On);
   Line : String := "                                                                ";
   N : Integer := 0;
   Status : Integer := 0;
begin
   Silver_IO.Input.Read_Line (Line, N, Status);
   if Status = 0 and then N = 4 and then Line (1 .. 4) = "look" then
      Silver_IO.Put_Line ("Hall.");
   end if;
end Main;
```

Only the following declarations and statements apply in this form.
All source, identifier, literal and token boundaries still apply. The
4,096-byte source limit includes the buffer initializer. No arithmetic
or concatenation is available here.

* Declare one initialized variable per declaration. Use `S : String := L;`
  with exactly 64 decoded printable characters, `I : Integer := d;` or
  `B : Boolean := True;` or `False` as the initializer. Every `d` in this
  form is an unsigned decimal numeral from 0 through 4096 with no leading
  zeroes except `0`. The String has bounds 1 through 64. The Integer
  object retains its full type.
* Use distinct names for variables and active loop indices, ignoring
  ASCII case. Exclude reserved words and `String`, `Integer`, `Boolean`,
  `True`, `False` and `Silver_IO`. An index leaves scope at its loop end.
* Include at least one syntactic `Silver_IO.Input.Read_Line (S, I, J);`.
  Pass a whole String variable and two distinct whole Integer variables
  positionally. The second receives the length and the third the status.
  All three are overwritten on every return. Even a read inside a skipped
  branch or an empty loop counts for admission.
* Other simple statements are `Silver_IO.Put_Line (L);` with one printable
  String literal, `B := True;`, `B := False;` and `null;`.
* Use nonempty statement sequences in Main, in each arm of an
  `if` statement (with optional `elsif` arms and optional `else`), and in
  each `for K in d .. d loop ... end loop;`. Nesting is allowed.
  Iteration is forward, including both bounds, with zero iterations
  when the lower bound exceeds the upper bound.
* A guard is a Boolean variable, its negation with `not`, an Integer
  variable or in-scope index compared with `d`, or a fixed prefix
  `S (1 .. k)` compared with a String literal of exactly `k` decoded
  characters, where `k` is a numeral from 1 through 64. Use `=` or `/=`.
  Chain these tests with only `and then` or only `or else` per guard.
  Evaluate left to right with short circuiting. Only the selected arm runs.

The input form has no `use` clauses, other imports, application packages,
user routines, tasks, command-line operations or indefinite loops.
The context and expression alternatives below belong to the other forms.

#### Returned lines and terminal states

Each call starts at the current position of standard input. It requests
one byte at a time, up to 112 attempts, stopping at the first LF (10),
EOF or reported error. A request can block. The limit bounds calls to
the external reader and gives no elapsed-time guarantee. Spaces count
as data. CR (13) is invalid payload, including in a raw CR LF pair.

| Status | First stop and preceding payload | Next call |
| --- | --- | --- |
| 0 | LF after 0–64 bytes, all printable ASCII (32–126) | Start just after LF |
| 1 | LF or EOF after 65–111 bytes, regardless of content | Continue after LF or remember EOF |
| 2 | EOF before any data, or remembered EOF | Return 2 |
| 3 | Read error at any attempt | Return 3 |
| 4 | 112 bytes without LF | Return 4 |
| 5 | EOF after 1–64 bytes, regardless of content | Return 2 |
| 6 | LF after 1–64 bytes including a nonprintable byte | Start just after LF |

On success, the length excludes LF. The buffer holds the exact payload
followed by spaces. Every other status gives length zero and 64 spaces.
EOF, error and lost framing persist across intervening statements.
Further reads in these states make zero external attempts. Even ignoring
the status cannot expose a discarded suffix as a new line.

Statuses 3 and 4 set process failure. Neither the reader nor later
successful output clears a previous failure. Statements continue in
source order. A returning reply completes its ordinary output and flush
handling before the next read. See the [external input assumptions](docs/trusted-boundary.md#standard-input)
and [validation record](docs/local-input.md).

### Context clauses and call names

In the static, argument and finite package forms the context before `procedure Main` or before the
selected application package body may name the two approved runtime packages
in grouped or separate clauses. Each physical unit draws runtime visibility
from its own context clauses.

```text
context_clause ::= "with" package_name { "," package_name } ";"
                 | "use" package_name { "," package_name } ";"
package_name   ::= "Silver_IO" | "Silver_Arguments"
```

The shell's required packages must each occur in a `with` clause. Any package
in a `use` clause must already have occurred in an earlier `with` clause.
Subject to those rules, clauses and names may be reordered or repeated without
an independent count limit; all bytes count toward the complete-source bound.
Context clauses cannot occur inside Main. Local `use` declarations, which Ada
permits, are also excluded: this fragment derives package use visibility from
context clauses and does not track changes to it inside Main. The bounded-package
form adds only its selected application package to `with`; it does not allow
`use` of that package. Other packages, `use type`, renamings,
and limited/private `with` clauses remain outside this fragment. Package
specifications retain their declaration-first form without runtime contexts.
These rules cover the selected runtime operations and bounded declaration
regions rather than general Ada visibility.

Each operation may use its qualified name. It may instead use its unqualified
name when a context `use` clause names its package and no local declaration hides
that operation, ignoring ASCII case:

| Operation | Qualified name | Optional named actual |
| --- | --- | --- |
| Output | `Silver_IO.Put_Line` or `Silver_IO.Put` | `Item => expression` |
| Input initialization | `Silver_Arguments.First_Or_Default` | `Default => L` |
| Validity | `Silver_Arguments.Input_Is_Valid` | None; no parentheses |
| Rejection | `Silver_Arguments.Reject` | None; no parentheses |

Calls taking arguments accept exactly one actual, either positional or
named with the formal parameter shown. The `=>` delimiter is contiguous; trivia
may surround it. Formal names compare without ASCII case distinctions and are
not affected by a local object named `Item` or `Default`. Named association does
not expand the admitted argument expressions or API placements.

Operation names remain legal local object names. Such an object hides the
unqualified operation but remains available for ordinary String expressions and
assignments. A qualified call also requires its package prefix to remain
visible. Formal, local and loop names, the enclosing procedure name, and visible
package declarations can hide an operation or package prefix. Unavailable outer
objects still hide identically named operations within a closed local frame.
Hiding only an operation does not hide a distinct, visible package prefix. An input declaration named
`First_Or_Default` must itself use the qualified initializer: Ada already hides
the unqualified function inside that object's declaration. For example,
`First_Or_Default : constant String :=
Silver_Arguments.First_Or_Default (Default => "world");` is legal, whereas
removing `Silver_Arguments.` is not.
A later declaration named `First_Or_Default` does not hide the function at the
earlier input initializer.

A `use` clause admits no additional operation or package object. Names such as
`Max_Length` and `Written_Bytes` can be read only when independently declared as
local Strings; visibility of the library entities does not admit their use.
The [Names and Calls sample](samples/names_calls.adb) combines grouped clauses,
unqualified existing calls and named actuals.

### Literals and names

A String literal is enclosed in double quotes and decodes only printable ASCII bytes
32 through 126. Doubled quotes encode one quote. Empty literals are allowed;
literal case, spaces and `--` are preserved. Tabs and line breaks cannot occur
inside a literal. All delimiters, escapes and trivia still count toward the
4096-byte source bound.
If a literal's final decoded character is `[`, its closing quote cannot be
immediately followed by an ASCII letter, digit or underscore. GNAT recognizes
that adjacency as the start of an encoded wide character even under the pinned
ASCII settings. Separate it with whitespace, a comment or punctuation; for example,
write `X = "[" then` or `X = ("[")then`. Other bracket literals and ordinary
literal/keyword adjacency retain their existing rules.

A declared name matches `[A-Za-z]([A-Za-z0-9]|_[A-Za-z0-9])*`: an ASCII letter
followed by letters or digits, optionally separated by single underscores, without a
trailing underscore. The 74 Ada 2022 reserved words, `String` and `Silver_IO` are
excluded ignoring ASCII case. In an argument-bearing shell, `Silver_Arguments` is
also excluded for **every** declaration. Names in the ordered declaration region must
be distinct ignoring ASCII case across String, Character, Integer and Boolean objects, named
Integer subtypes, named Integer-array types, Integer/Boolean-array objects and
Main-local functions/procedures. Loop indexes and elements
have the scoped hiding rules below. `Main` is legal; `Silver_Arguments` remains legal
in the static shell. Every reference matches the entire declared identifier ignoring
ASCII case. There is no additional identifier-length limit beyond the complete source
bound.

### Ordered declarations, names and copies

After the pragma, each nonargument output form has zero or more declarations:

```text
declaration ::= name ":" [ "constant" ] "String" ":=" expression ";"
              | name ":" [ "constant" ] "Character" ":=" character_expression ";"
              | name ":" [ "constant" ] "Boolean" ":=" condition ";"
              | name ":" [ "constant" ] integer_subtype_mark
                [ "range" static_scalar_expression ".." static_scalar_expression ]
                ":=" scalar_expression ";"
              | "subtype" name "is" "Integer" "range"
                static_scalar_expression ".." static_scalar_expression ";"
              | integer_array_type | named_integer_array_declaration
              | integer_array_declaration | boolean_array_declaration
              | scalar_function | scalar_procedure
integer_subtype_mark ::= "Integer" | earlier_named_integer_subtype
```

Each declaration introduces exactly one name. Every object initializer is required;
a String initializer may read or slice earlier String constants or mutable objects and
use Integer Image; an Integer initializer may read earlier initialized Integer
constants or mutable objects, including earlier initialized array components.
A Boolean initializer uses the condition grammar below and may read earlier
initialized Boolean objects or Boolean-array components and existing Integer, String, Character, length and validity
predicates. A Character initializer reads earlier Character objects or indexed
fixed-bound Strings, or uses a printable Character literal. Typed Integer/Boolean
calls are available in these expressions under the caller-frame rules below,
including Image arguments, String slice endpoints and Character indexes.
Forward, cyclic and self-initializer references are excluded. Each String
initializer evaluates its literals, earlier names, slices, images and concatenations
immediately; parenthesized subexpressions preserve their grouping. A name
contributes the source object's current bytes:
a later write to the source does not change its earlier copies. Constants are
readable but cannot be assignment targets. Declarations may be unused.

An argument-bearing form first declares exactly one immutable `D` using
`First_Or_Default`, as specified below; ordinary declarations then follow and
may copy `D` or any earlier initialized object. Further calls or placements of
that API are excluded in this milestone. Every declaration executes before
body guards; later path facts cannot justify an earlier initializer.

Initialization fixes each object's bounds. An initializer using only static-length
values has a known fixed length and singleton inferred first and last bounds.
Copies and slices retain their actual bounds, including inverted null ranges.
During declaration elaboration, each String operand in source order must also
leave nonempty inferred first- and last-index intervals for the accumulated
prefix, until the first dynamic-input operand. This includes String comparisons
inside Boolean initializers and operands inside parentheses. A definitely empty
prefix takes both the next operand's first- and last-index intervals directly.
Otherwise, a definitely nonempty prefix keeps its first-index interval; a possibly
empty prefix joins that interval with the next operand's. In these latter two
cases, the extreme last indices are the resulting first-index extremes plus the
accumulated minimum and maximum lengths respectively, minus one; both must fit
Integer. If the accumulated minimum length is zero, this computed last-index
interval also includes the right operand's last-index interval. This conservative
elaboration rule keeps inferred String bounds representable; it is a Silver
restriction, not an Ada grouping rule.
A dynamic initializer must have exactly one dynamic
occurrence and no nonempty non-input contribution, since it executes before guards
and must fit for every `d <= 4096`. Such an object and `D` share the symbolic
selected-input length `d`; each object's bounds remain fixed during that execution.
This length relationship survives copies, including mutable-source snapshots.
Native String binding storage retains `4096 / 12 = 341` slots. Scalar storage
has `4096 / 7 = 585` slots because even `A:S:=0;`, using a one-letter named
subtype, consumes seven source bytes. Both capacities follow from the complete
source bound and minimum declaration/formal spellings; they are not independent
language restrictions on declaration counts.

<a id="immutable-integer-expressions-and-comparisons"></a>

### Integer objects, expressions and comparisons

The predefined `Integer` range on the pinned native targets is -2147483648
through 2147483647. A named subtype declaration has the form
`subtype S is Integer range L .. U;`. It must name the visible predefined
Integer directly, and introduces a static nonempty range contained in Integer.
It constrains Integer values without creating a distinct type. Earlier named
subtypes may be used in scalar constant or mutable declarations, fixed
array component marks, scalar function parameter/result marks and scalar
procedure parameter marks. Subtype alias chains, derived types, conversions and
subtype attributes, including `S'Image`, are excluded.
The new subtype's name cannot be `Integer`, ignoring case. This is a Silver
scope restriction that keeps the predefined parent distinct from declared
subtypes; it does not introduce a new Ada naming rule.

Every scalar object declaration requires an initializer and may be constant or
mutable. Its subtype mark is the visible Integer or an earlier named Integer
subtype. An optional object-local `range L .. U` further constrains either kind
of object; without it, the declared range is the range of its subtype mark.
Both endpoints must fit that range and satisfy `L <= U`. Subtype and object
range endpoints use the scalar
expression grammar below, restricted to literals, earlier Ada-static Integer
constants and visible static Integer-array bounds queries. Every bound-expression
intermediate must fit Integer. Dynamic range
constraints remain excluded.
Requiring static endpoints is a current Silver scope restriction, not an Ada
requirement: Ada permits dynamic object constraints. Admitting those would need
an elaboration and bound-lifetime argument for captured bounds.
Integer, Boolean, Character and String values are distinct, with no implicit conversion.
In particular, a one-byte String is not a Character.

At runtime, declaration elaboration computes each concrete initial value in
source order. Admission checks an abstract interval containing every possible
value against the declared range; Boolean information and String/array shape
facts similarly contain the corresponding concrete snapshots. A call contributes
its complete declared result interval, so its initializer need not infer a
singleton. Copies and subsequent expressions propagate that interval without
choosing a concrete execution or a range endpoint. Where the earlier inputs are
singletons, call-free declarations retain their existing exact precision.
Later initializers capture actual values:
after `A : Integer range 0 .. 99 := 7`, `K : constant Integer := A` captures 7,
and `S : String := Integer'Image (A)` captures ` 7`. A later assignment to A
changes neither snapshot. Knowing the initial value does not make A or K
Ada-static. Static range endpoints may use only constants whose subtype and
initializer are recursively static under Ada RM 4.9; mutable objects, loop
indexes and constants initialized from them cannot supply an endpoint.
Constants declared with a named subtype and a recursively Ada-static initializer
remain Ada-static. An exact snapshot of a mutable object or an array component
does not become static by using a named subtype. A call, or a value derived from
a call, is never Ada-static, even when its inferred interval is a singleton.
Routine locals are freshly initialized on every invocation. Admission intervals
describe their possible values; they do not replace runtime initialization.

A subtype name is metadata, never a scalar or String value, an assignment
target, an iterable or an expression operand. Its declaration follows the
same ordering, case-insensitive uniqueness and reserved-name rules as objects.
It can hide a use-visible operation, and a loop index or element can hide its
spelling in the loop body. These rules do not create subtype conversions.

```text
scalar_expression ::= [ sign ] scalar_term { adding_operator scalar_term }
scalar_term       ::= scalar_factor { multiplying_operator scalar_factor }
scalar_factor     ::= scalar_primary | "abs" scalar_primary
scalar_primary    ::= scalar_integer_literal | scalar_name
                    | "(" scalar_expression ")"
                    | indexed_integer_component | integer_array_bound_query
                    | integer_function_call
adding_operator   ::= "+" | "-"
multiplying_operator ::= "*" | "/" | "mod" | "rem"
sign              ::= "+" | "-"
```

Here `scalar_name` denotes a visible initialized Integer object, loop index or loop element.
Indexed Integer components follow the array rules below. Each scalar expression
has one through sixty-four operands: literal/name leaves and, for each indexed
read, one array-name operand plus every operand of its subscript. Each Integer-array
bounds query is one operand and consumes no operator; its synthetic bound arithmetic
does not consume the user operator budget. An Integer function application is one
leaf of its enclosing scalar expression; each embedded Integer/String expression
in an actual keeps its independent 64-operand limit. Boolean expressions retain
their existing absence of a separate leaf limit. Descendant actual leaves are not charged to
the enclosing expression again. Every arithmetic/concatenation operator in all
nested actuals still counts once toward the source-wide 63-operator limit.
There is no separate call-depth cap within the complete-source bound.
Ordinary Ada precedence applies:
`abs` consumes one primary; multiplying operators bind more tightly than adding
operators; operators at the same level associate to the left. Parentheses
preserve the explicitly grouped tree. Every intermediate on that tree must
pass the interval check. The pinned GNAT/SPARK producer follows this textual
association, as recorded in [the trusted boundary](docs/trusted-boundary.md#audit-of-the-boundary).

A leading sign applies to the entire first multiplying term: `-5 mod 3` is
`-2`, while `(-5) mod 3` is `1`. It may precede a name, group or `abs` factor.
A sign on the right of a binary operator needs a group: `1 + (-2)` is admitted,
while `1 + -2` and `1 * -2` are excluded. `abs -2` and `abs abs 2` need grouping
around their signed or repeated unary operand. Parentheses have no separate
depth limit within the complete-source bound.

Scalar numerals use the decimal/based spelling and exponent rules described
below for length literals, with magnitude at most 2147483648. This larger
magnitude permits the directly signed minimum `-2147483648`; every resulting
scalar value must still fit Integer. The directly signed minimum is a complete
first term; to multiply or divide it, group it as `(-2147483648) / 2`.
`2147483648`, `+2147483648`, `(-(2147483648))` and `-2147483648 / 2` are
excluded because their unsigned intermediate is outside Integer. The exponent
remains nonnegative and at most 4096, even for zero. Exponentiation as an
expression operator remains excluded. The `abs`, `mod` and `rem` keywords are
whole tokens, without case distinctions; `Absent`, `Model` and `Rem2` are names,
not operator prefixes. The `/=`
comparison is distinct from division.

Admission propagates closed Integer intervals. During declaration checking,
earlier objects contribute their initializer intervals, retaining exact values
where the existing call-free rules infer singletons. In the executable body,
constants retain their captured intervals, subject to selected guard refinement.
Mutable objects initially contribute their
declared ranges; assignments and selected scalar guards update their current
read intervals as specified below. Loop indexes use their captured intervals,
subject to selected guard refinement. Addition and subtraction use
their endpoint bounds, multiplication uses the minimum and maximum of the four
endpoint products, and negation reverses and negates the endpoints. Absolute
value preserves a nonnegative interval, reverses and negates a nonpositive
interval, or yields `[0,max(-lower,upper)]` when the interval crosses zero.
It rejects a nonempty interval containing Integer's minimum value. Every
intermediate result must fit Integer for the entire inferred interval. The
analysis does not exploit correlations such as two occurrences of the same
index or repeated calls, including calls on the same actuals. An Integer call
always contributes its full declared result interval, independently of literal
actuals, body constants or earlier results.

Division truncates toward zero. `rem` has the dividend's sign or is zero;
`mod` has the divisor's sign or is zero, following Ada RM 4.5.5. For every
operator, a nonempty divisor interval containing zero is rejected before
empty-operand propagation. This is a uniform conservative Silver rule even
when an empty dividend would make execution vacuous, not an Ada restriction.
If an operand interval is empty, multiplication is rejected when either operand
interval contains zero, and `mod` or `rem` is rejected when the divisor interval
contains 1 or -1. The divisor-zero check still comes first. These conservative
Silver restrictions prevent the pinned frontend from folding an unreachable
expression to a static value that it rejects in the enclosing context. They
also exclude some expressions the frontend would accept. Other empty-operand
results are empty. Static illegal subexpressions are independently rejected
before their enclosing operation.
For nonempty operand intervals `[a,b]` and `[c,d]`:

| Operator | Inferred result interval |
| --- | --- |
| `/` | The minimum and maximum of the four endpoint quotients, each truncated toward zero. The complete result interval must fit Integer. |
| `mod` | Exact result for two singleton intervals; otherwise `[0,d-1]` for positive divisors or `[c+1,0]` for negative divisors. |
| `rem` | Exact result for two singleton intervals; otherwise let `M = max(abs c, abs d)-1` mathematically. The lower endpoint is `max(a,-M)` if `a < 0`, else zero; the upper endpoint is `min(b,M)` if `b > 0`, else zero. |

Every intermediate must still fit Integer. Quotient rejects intervals that can
jointly reach `-2147483648 / (-1)`; `mod` and `rem` permit that pair and return
zero. Mathematical magnitudes in the rule do not widen application Integer;
an application `abs` must independently pass its interval check. These are deliberately conservative
interval rules: no general operand correlation is used, and a safe runtime
value alone does not establish admission. Selected guards may narrow the incoming
interval before the operation; the operator rules themselves are unchanged.

An empty index interval makes remaining index-dependent arithmetic safety
vacuous only after the zero/unit identity restrictions above. It never permits
an out-of-range static subexpression. Integer assignments additionally
require a nonempty RHS interval, including in empty loops and unreachable arms.

Scalar comparisons admit `=`, `/=`, `<`, `<=`, `>` and `>=` between scalar
expressions and compose with the existing short-circuit predicates. Both
operands must pass the incoming expression check before refinement, including
all static subexpressions. A comparison refines a bare visible mutable or immutable Integer
name, Integer formal name, loop-index name or loop-element name against an
Ada-static nonempty singleton Integer expression, in either operand order. Refinement follows resolved binding
identity, so shadowed names remain distinct. Parentheses around a whole condition
preserve refinement; parentheses around the target scalar name, arithmetic
targets and variable-to-variable comparisons do not refine. A nonstatic singleton,
including an immutable snapshot copied from a mutable object or a singleton loop
index, cannot supply the threshold. Immutable object snapshots may have
nonsingleton intervals and refine under the same rules in Main, closed locals
and package routines. Refinement changes analysis facts, never the captured
value or writability; declaration-derived Ada-staticness remains separate.

For each true or false outcome, intersect the target's current interval with
the comparison constraint (complementing the operator for false, and swapping
it for reversed operands). Retain the incoming interval if that refinement is
empty. Thus a contradictory guard does not create a new empty mutable interval
or bypass a statically illegal subtree; an already empty index stays empty.
Use the smallest closed interval covering the selected values: `X /= 0` removes
zero at an endpoint, but an interval crossing zero retains zero in its hull.
Separate `X > 0` and `X < 0` arms can justify division for both signs. Other
comparisons retain incoming scalar facts. Scalar impossibility does not prune
the independent input/String context.

True and false flows pass to the corresponding arms; `elsif` receives the
preceding false flow, and `not` swaps outcomes. An `and then` RHS receives the
left-true flow and an `or else` RHS the left-false flow, for every scalar read,
including Image arguments nested in String expressions. Branch exits and
alternative outcomes join each scalar identity by interval hull; an omitted
else contributes the false flow. These rules add no grammar or relational facts
between different objects.

The type mark used in a declaration must be visible; `Integer` must be visible
in Integer Image expressions and as the parent of a subtype declaration.
An Integer object, Integer-array object, named Integer-array type or Integer subtype
cannot itself be named `Integer`. A String object named
`Integer` remains legal, but hides the type in its own initializer and later
source. An earlier named subtype remains usable for scalar objects and array
components when a String object later hides the predefined Integer mark.

### Boolean objects and expressions

Every Boolean object has the predefined type `Boolean`, an initializer, and
optional `constant`. There are no Boolean subtype declarations, range constraints,
Image operations or enumeration loops. Fixed-size arrays of Boolean use the rules below. A Boolean value is admitted in a
Boolean initializer, Boolean assignment RHS or existing condition position;
output and Integer/String expressions retain their own types.

`Boolean`, `True` and `False` are ordinary predefined names, not reserved words.
The `Boolean` type mark must be visible at the declaration; a different-kind
declaration named `Boolean` hides it. A Boolean object cannot itself be named
`Boolean`, because its declaration hides that type mark. Declarations of other
kinds named `True` or `False` hide those literals. Boolean objects may have those
names when the initializer does not refer to the new object:
`True : Boolean := False` is permitted; `True : Boolean := True` is an excluded
self-reference. Lookup is case-insensitive and follows the same ordered
declaration and scoped loop hiding rules as other names.
A Boolean object named `Integer` hides the predefined Integer mark, including
in its own initializer and later Image expressions. An Integer index or element
named `True`, `False` or a Boolean object's name denotes that Integer binding
within its scope. Leaving the loop restores the outer visibility.

Initialization evaluates and stores the current Boolean value. Later initializers
capture that value; changing the original does not change a constant or mutable
copy. Assignment requires a visible mutable Boolean target and Boolean RHS,
and changes only that target's value. Constants and Integer loop binders cannot
be Boolean assignment targets, even in an empty loop or unreachable arm.

A Boolean literal, stored Boolean name, Boolean-array component or Boolean
function result contributes the incoming scalar and
String/input facts unchanged to both outcomes. It retains no relationship with
the predicate that computed its value. Consequently, saving `D /= 0` in a flag
does not justify later division under that flag, even before a later write to D.
Saving an input-length or validity predicate likewise does not establish those
facts when the stored flag is subsequently read. Boolean initialization and
assignment preserve the existing Integer intervals, String bounds and input
facts; evaluating their RHS still requires every reached expression to be safe.
Declaration checks use the sound initializer intervals of earlier Integer
objects and individual array components, preserving existing exact singleton
precision. Body checks retain the existing flow and component rules. Opaque
Boolean call results establish no argument, scalar, String-bound or validity fact.

### Small nonrecursive scalar functions

Functions are local to Main and appear among its ordered declarations, after
argument initialization in an argument shell. They use ordinary Ada syntax:

```text
scalar_function ::= "function" name "(" formal { ";" formal } ")"
                    "return" function_type "is" function_definition
function_definition ::= { function_local }
                    "begin" { function_statement }
                    "return" function_result ";" "end" name ";"
                  | "(" function_result ")" ";"
formal          ::= name ":" "in" input_type
input_type      ::= function_type | earlier_named_integer_array_type
function_type   ::= integer_subtype_mark | "Boolean"
function_call   ::= visible_earlier_function "(" scalar_association
                    { "," scalar_association } ")"
scalar_association ::= [ formal_selector "=>" ] actual
integer_function_call ::= function_call with an Integer result
boolean_function_call ::= function_call with a Boolean result
```

The package section extends these typed call categories to its qualified and
zero-formal spellings, subject to the caller's existing visibility role.

Each formal has exactly one name, explicit `in` and no default. There is at
least one formal. Integer marks resolve to visible predefined Integer or an
earlier named Integer subtype; Boolean resolves to the visible predefined type.
Array input marks resolve to earlier visible named constrained Integer-array types;
results remain scalar `function_type`. Mixed scalar/array formal lists are admitted.
Inline range constraints, zero-formal functions, overloads,
forward declarations and nested functions are excluded. These are Silver scope
restrictions. Explicit `in` and single-name formals also preserve the existing
source-derived binding capacities: even `X:in T;` consumes seven bytes and
`X:in Boolean;` consumes thirteen, with the closing `)` replacing the final
semicolon. Local objects, formals and loop binders consume disjoint source.

A block-bodied function has initialized local Integer/Boolean objects using the
existing scalar declaration forms; `function_local` admits only those forms.
Initializers may call earlier functions using literals, earlier locals and
admitted type metadata. Their sound initializer intervals preserve the ordinary
call-free singleton and staticness rules. Initializers cannot read formals,
outer objects or package values/calls. Earlier visible named
Integer-array type bounds queries remain available; queries on array formals
become available only at body entry. Local range constraints
use literals and earlier Ada-static local constants, or earlier named subtype
marks. Local subtype declarations, Strings, Characters and arrays are excluded.
The closed local frame keeps this first function increment independent of outer
elaboration and aggregate state; these exclusions are not Ada requirements.

`function_statement` admits null, local scalar assignment,
conditionals and counted `for ... in` loops, recursively under the same
restriction. Conditions use Boolean literals/names, Integer comparisons and
Boolean logic; String/Character/String-length/validity predicates are excluded.
Integer-array bounds queries remain scalar atoms in Integer comparisons.
There is exactly one return at the end of the outer function statement list,
with no early or nested return. Zero preceding statements are allowed.
`function_result` is an ordinary scalar expression for an Integer result or
one of these pure conditions for a Boolean result, including typed calls and
nested actuals. The terminal return rule makes return coverage explicit
without a separate early-return flow analysis.

An expression function uses the alternative `is (function_result);`, with the
same signatures, result checks, scope, earlier-call ordering and full-domain
requirements. It has no local declarations or statement sequence. Its expression
is the actual Ada body proved and compiled; it is not rewritten to a hidden
block body or assumed result oracle. Unused expression functions require the
same complete safety and termination assurance as other bodies.

A body can read its formals and locals and call already completed functions;
it cannot read or write outer objects, perform output, acquire/query input or
Reject. Earlier Integer-subtype and named Integer-array type metadata remains
visible. Ordinary case-insensitive name
rules and predefined-name hiding still apply even when an outer object is not
readable. Main declaration names are distinct across functions and other
objects/subtypes. Formal and local names are distinct within the function and
cannot collide with earlier Integer-subtype or named Integer-array type names.
This restriction reuses the ordered type environment rather than adding type
shadowing. The complete formal slice hides matching outer names even when those
formals are unavailable in a closed initializer. Local values
and loop binders may hide earlier function names, preventing calls through those
spellings. Each block body's closing function name must match its opening name.

Every body is checked over the full product of its declared formal domains,
including an unused function. Integer formals enter with their full subtype
intervals; they are immutable and nonstatic, support bare-name guard refinement,
and retain entry facts across mutable widening in loops. Boolean formals retain
no predicate relation. Array formals are read-only and every component read
contributes the full declared component interval, independent of caller aggregates.
Their fixed bounds queries are static. Returned Integer intervals must be
nonempty and contained
in the declared result subtype, even in unreachable code. Each function becomes
callable only after its complete definition, including a matching closing name
for a block body, passes admission.
Earlier-only calls exclude both direct and indirect recursion; finite counted
loops and that call ordering establish termination.

A typed call is an Integer scalar primary or Boolean condition primary in every
existing executable position of that kind: scalar/array-cell assignment,
arithmetic and grouping, relations and Boolean logic, Image/String consumers,
String/array subscripts, legal slice endpoints, counted-loop bounds, returns,
ordered output-prefix RHSs and nested scalar actuals. Declaration initializers
use the same typed expressions under their separate frame and snapshot rules.
Calls introduce no String/Character/array results or implicit conversions.
Ada-static bounds, aggregate choices and guard thresholds still exclude calls,
including calls with singleton result subtypes. Existing conditional-region
slice restrictions remain in force.
Integer actuals use scalar expressions and Boolean actuals use conditions in
the caller's permitted scope, including nested typed calls. Array
actuals are bare visible initialized named-array objects or enclosing array `in`
formals with exactly the same positive declaration identity as the formal type.
Equal bounds and components do not make distinct declarations interchangeable;
anonymous arrays cannot be actuals. Read-only repetition and forwarding to an
earlier function are permitted.
Actuals use the [scalar association rules](#named-scalar-argument-associations)
and match every formal exactly once. All are checked
against the same incoming state at every nesting level, before assignment: Boolean outcomes do not
refine later actuals, because Ada does not require an argument evaluation order.
Integer actual intervals must be nonempty and contained in formal subtypes.

An Integer call contributes exactly its declared result interval, regardless of
the particular actual or function body. Each enclosing operation and consumer
checks that full interval; a scalar assignment requires the resulting interval
to fit the destination's declared range and replaces its current read interval.
Boolean call results carry
no facts about arguments, scalar ranges, String bounds or input validity.
All other caller stores and facts are preserved. An actual can read the assignment
target's incoming value. Nested actual and transitive callee reads contribute
to effect summaries and writable-alias checks, including hidden package state
where the caller role permits it. Formal selector labels are not object reads.
Recursive array-read restrictions apply inside every nested actual: an array
subscript contains no component read, and a counted bound contains no
constant-object or read-only-formal component read. Mutable component reads in
counted bounds retain their existing rules.
These rules permit calls inside existing Main branches,
counted loops and constant Integer-array iteration.

The complete 4,096-byte source bound remains shared by all declarations and
bodies. Each embedded scalar/String expression keeps its 64-operand limit, and
all Main/function arithmetic and concatenation share the 63-operator budget;
Boolean logic/comparisons do not consume that budget. No budget resets at a
function boundary. Pooled signature/formal storage follows source length and
adds no independent function/formal count restriction.

### Small nonrecursive scalar procedures

Procedures are local to Main, among its ordered declarations and after argument
initialization when present. The selected forms are:

```text
scalar_procedure ::= "procedure" name [ "(" procedure_formal
                     { ";" procedure_formal } ")" ] "is" { function_local }
                     "begin" output_initialization_prefix
                     { procedure_statement } "end" name ";"
procedure_formal ::= name ":" parameter_mode function_type
                   | name ":" "in" earlier_named_integer_array_type
parameter_mode   ::= "in" | "out" | "in" "out"
procedure_call   ::= visible_earlier_procedure [ "(" procedure_association
                     { "," procedure_association } ")" ] ";"
procedure_association ::= [ formal_selector "=>" ] procedure_actual
```

A procedure may have zero formals, only `in` formals, or writable formals.
Zero-formal declarations and calls omit the whole parenthesized list; `P()` is
not an alternative. Each listed formal has one name, an explicit mode and no
default. `function_type` and
`function_local` reuse the Integer/Boolean and initialized-local rules above.
There are no inline formal range constraints, overloads, forward declarations,
nested subprograms, default formals, String/Character signatures, array results
or writable array formals, or local subtype/array declarations. Array `in`
formals may mix with scalar formals under the same read-only rules as functions.
These scope restrictions keep the
signature, frame and source-capacity rules bounded; they are not Ada rules.

`output_initialization_prefix` consists of exactly one ordinary assignment for
each `out` formal, in formal declaration order, immediately after `begin`.
It is empty when there are no `out` formals; in that case at least one ordinary
body statement is required, because Ada statement lists are nonempty. No null statement, standalone call, condition,
loop or assignment to another target may intervene. Each RHS uses the existing
Integer expression or pure Boolean condition grammar. It can read initialized
locals and `in`/`in out` formals, including checked components and static bounds
queries of array `in` formals, but no `out` formal, including one initialized
earlier in this prefix. Typed calls are permitted, but their nested actuals
cannot read any `out` formal. All prefix
expressions are checked in the same pre-output frame; each Integer result must
have a nonempty interval contained in its output formal's declared range.

The prefix gives an explicit initialization boundary without general
path-dependent definite-assignment analysis. Ordinary body analysis then starts
each writable Integer formal at its full declared range, regardless of the
prefix RHS interval. This conservative entry rule reuses the complete-domain
frame analysis. Later ordinary assignments and guards refine those ranges in
the usual way. For example, an `out` formal of range `0 .. 9` initialized to `1`
still needs a guard before an ordinary `(X + 1)` assignment back to X; an ordinary
post-prefix `X := 1;` establishes the usual narrower flow fact.

`procedure_statement` admits local scalar assignment, including typed calls,
procedure call, null, scalar/Boolean conditionals, counted loops and the
[procedure runtime effects](#procedure-runtime-effects) below, recursively.
The object frame remains closed: no outer object reads or writes, input
acquisition, local Strings/Characters/arrays or return statements. Local initializers may call earlier functions over literals, earlier
locals and admitted type metadata; formals, outer objects and package values/calls
remain unavailable in this closed initializer frame.
`in` formals are immutable; `in out` and initialized `out` formals are mutable.
Procedure bodies may call only earlier completely accepted subprograms.
Function bodies keep their current scope and cannot call procedures in this
increment. Earlier-only calls and finite loops establish termination.

Case-insensitive name hiding and distinct-declaration rules apply across
procedures, functions and other Main declarations. Formal/local names are
distinct within a procedure and cannot collide with earlier Integer-subtype or
named Integer-array type names.
All unavailable formals still hide identically named outer objects and operations
in closed initializers. Unavailable output formals retain that hiding throughout
the prefix. Locals and loop binders can hide
earlier callable names. Each closing procedure name matches its opening name.
Every procedure, including an unused one, is checked over the full product of
the declared `in` and `in out` domains; calls cannot narrow that obligation.

Calls are standalone statements in Main and admitted procedure bodies, including
branches and finite loops. The [scalar association rules](#named-scalar-argument-associations)
match every formal exactly once.
A scalar `in` actual is an ordinary Integer expression or Boolean condition in the
caller scope. An array `in` actual follows the exact positive named-type identity
and bare object/formal rules above; repetition and forwarding to an earlier
procedure are permitted. Every array component is checked over its full declared
domain, including unused procedures. An `out` or `in out` actual is an existing
mutable bare scalar name
of the same kind; constants, immutable formals, loop indexes/elements, parenthesized
names and array components cannot be writable actuals. Scalar input actuals may
contain nested typed function calls; procedures remain standalone statements.
These restrictions make the copy-back and alias rule
explicit without general lvalue or alias analysis.

Check every input actual against the same incoming state. Integer `in` and
`in out` actual intervals must be nonempty and contained in the formal range;
Boolean outcomes cannot refine another actual. For every writable Integer
actual, the formal's entire declared range must fit the actual object's declared
range. In particular, `in out` requires both incoming containment and outgoing
containment. These requirements apply even in unreachable arms or empty loops,
preserving the existing nonempty-expression and frontend-acceptance rules.

Writable targets must be pairwise distinct by kind and binding identity.
A writable target cannot occur in another actual's read expression, including
nested actuals and transitive callee reads; its own
`in out` incoming read is permitted. This conservative rule excludes conflicting
copy-back and avoids depending on an argument or copy-back evaluation order.
All inputs are evaluated before caller updates. On return, each written Integer
target receives the corresponding formal's full declared interval, discarding
its previous target refinement. Boolean results retain no predicate relation.
Every other caller value and String/array store is preserved. The invocation's
runtime effects update the caller's path summary as specified below; writable
Boolean results themselves provide no validity or interval facts.

All Main, function and procedure declarations and bodies share the existing
4,096-byte source and 63-operator limits. Existing per-expression limits remain;
no budget resets at a procedure boundary. Signature/formal storage is pooled and
derived from the admitted source spellings. Report capacity and exact native
initialization/copy-back obligations are recorded with the capability evidence.

### Procedure runtime effects

After local initialization and the complete ordered output prefix, Main-local
and package procedures may call `Silver_IO.Put`, `Silver_IO.Put_Line` and
`Silver_Arguments.Reject`, and use `Silver_Arguments.Input_Is_Valid` in admitted
Boolean expression positions. This includes nested typed actuals in ordinary
statements. Existing runtime naming, association and String-expression rules
apply. Output expressions can combine literals, grouping, concatenation and
Integer Image of visible scalar expressions and calls. This does not introduce
String formals or outer Main String capture. Functions, closed initializers and
output-prefix expressions retain their existing effect-free restrictions.

Every procedure body, including an unused one, is checked over its full declared scalar,
array and private-state domains with both possible immutable input-validity
values. The checker derives two conservative facts about each completed
procedure: whether an invalid invocation may make any output call, and whether
every invalid invocation must perform a new Reject. These facts describe only
the invocation's own events. A prior caller rejection cannot establish the
callee's must-reject fact. Empty output still counts as a call and flush.

Each call evaluates its inputs, performs one invocation in the current argument
world, and returns its values, state writes and ordered runtime events together.
A caller's reachable invalid path inherits the callee's possible invalid output;
a callee's guaranteed invalid rejection establishes that the caller has rejected
on that path. Branch joins preserve rejection only when every reachable invalid
arm rejects. A possibly empty loop cannot by itself establish that rejection;
loop bodies and later iterations retain all applicable output risks. Ordinary
Boolean inputs or results carry no implicit argument-validity relation.

Main's argument shell must still reject every invalid-input execution without
any output call. A wrapper procedure may call an unconditionally printing helper
and inherit its invalid-output risk. Main must then exclude invalid input on
any path that reaches that risk, possibly through several wrappers. A helper
may instead use its own validity guard and Reject. Reject returns without establishing validity or
ending the sequence; output after it still needs the usual path justification.
Output failure and rejection status remain sticky through later operations.
A static program retains its existing raw-argument behavior; merely importing
`Silver_Arguments` or defining an unused querying helper does not acquire input.
The explicit initializer requirement for Main's resolved transitive query/Reject
calls applies even to calls in dead arms and empty loops.

Main-local procedures call only earlier local routines. Package procedures call
only earlier package routines. Main may call either kind; a local-to-package
call is not added by this capability. The physical unit containing each runtime
call must supply its own real context. Unused and unreachable procedure bodies
remain included in its native report inventory. No new runtime API, argument
acquisition site, effectful function or task/protected-operation output is added.

### Bounded library packages

An application may consist of exactly one library package specification, its
matching body, and Main. The three original files share the 4,096-byte source
limit and 63 arithmetic/concatenation-operator limit. Comments end at each file's
own end; source bytes are never joined into an Ada compilation unit. These
bounds retain the current proof-cost and storage limits rather than granting a
new allowance for each file.

Invoke `silver check`, `compile` or `run` on the Main source. Its context selects
one simple application package name, ignoring ASCII case. That name excludes
`Main`, the selected runtime unit names, `Ada`, `Interfaces`, `System`, `GNAT`, and
the direct identifier declarations in the pinned frontend's `Standard` package:
`Boolean`, `False`, `True`, `Integer`, `Natural`, `Positive`, `Short_Short_Integer`,
`Short_Integer`, `Long_Integer`, `Long_Long_Integer`, `Long_Long_Long_Integer`,
`Short_Float`, `Float`, `Long_Float`, `Long_Long_Float`, `Character`,
`Wide_Character`, `Wide_Wide_Character`, `String`, `Wide_String`, `Wide_Wide_String`,
`Duration`, `Constraint_Error`, `Program_Error`, `Storage_Error`, `Tasking_Error`,
`Numeric_Error` and `ASCII`. These exclusions also ignore ASCII case.
The first group prevents
unit-file collisions with the runtime; the pinned frontend does not permit
recompiling the language-defined Ada/Interfaces units and rejects a replacement
System specification. The pinned SPARK producer treats `GNAT` routines as runtime
entities and emits assumptions instead of the required application proofs, so
that package identity is also excluded. Ada RM A.1 disallows a library-unit
homograph of a declaration in `Standard`; the list includes the pinned GNAT
implementation-defined numeric types and the obsolescent `ASCII` package.
`Standard` itself and character image labels such as `Nul` are not declarations
within `Standard` and remain legal package identities.

The additional names `Calendar`, `Text_IO`, `Directio`, `Ioexcept`, `Machcode`,
`Sequenio`, `Unchconv`, `Unchdeal` and `Interfac` are excluded, ignoring ASCII
case. Their lowercase filenames collide with the pinned runtime: the first
eight trigger predefined-unit assumptions in place of required application
analysis, and `interfac.ads` shadows the `Interfaces` specification needed by
the runtime. This is a Silver/pinned-toolchain restriction, not an Ada ban on
replacing the obsolescent library renamings (Ada RM J.1(10)). The distinct
spellings `Direct_IO`, `IO_Exceptions`, `Machine_Code`, `Sequential_IO`,
`Unchecked_Conversion` and `Unchecked_Deallocation` remain admitted.

The driver reads `name.ads` and `name.adb` from the Main source's directory,
using the full lowercase package name. Each file contains exactly its selected
compilation unit. Missing or unreadable selected files are input errors. The
driver selects only these siblings. Proof and native compilation use
byte-identical snapshots of all three original units. The private package
snapshot stem is the lowercase name through 64 ASCII bytes, inclusive, and
`pkg_unit` for longer names. The generated project maps those snapshots to
the full package unit name at index one. The stem rule applies to workspace
filenames and imposes no additional language-level identifier limit.
[Package artifact names](docs/evidence/package-artifact-names-20261211/README.md)

```text
package_specification ::= "package" name "is" spark_pragma
                          (package_export* | protected_package_spec_items | task_package_spec_items)
                          "end" same_name ";"
package_export ::= package_integer_subtype | package_constant | package_signature
package_integer_subtype ::= "subtype" name "is" "Integer" "range"
                            static_scalar_expression ".." static_scalar_expression ";"
package_constant ::= name ":" "constant" package_scalar_mark [ package_integer_constraint ]
                     ":=" package_initializer ";"
package_signature ::= "function" name [ "(" package_formals ")" ]
                      "return" package_scalar_mark ";"
                    | "procedure" name [ "(" package_formals ")" ] ";"
package_body ::= { context_clause } "package" "body" same_name "is" spark_pragma
                 (package_state* package_completion* | protected_package_body_items) "end" same_name ";"
               | "package" "body" same_name "is" spark_pragma task_package_body_items "end" same_name ";"
package_state ::= name ":" package_scalar_mark [ package_integer_constraint ]
                  ":=" package_initializer ";"
package_integer_constraint ::= "range" static_scalar_expression ".." static_scalar_expression
package_scalar_mark ::= "Integer" | "Boolean" | earlier_exported_integer_subtype
```

`package_initializer` is a scalar Integer expression or Boolean condition,
according to its mark, using only earlier visible package declarations and the
existing static arithmetic and range rules. Every private state declaration
requires an exact initial value within its declared domain. Specification
constants and subtypes elaborate in source order before ordinary private body
state. The protected form below adds its own declaration order.
An optional object-local range applies only to Integer state/constants and must
be a static nonempty subset of the selected subtype. There is no executable
package-body elaboration statement sequence or callable initializer in this fragment.

An ordinary package specification can export initialized Integer/Boolean
constants, nonempty named Integer subtypes and scalar routine signatures.
It must export at least one routine requiring a body. The
[protected form](#library-level-protected-scalar-object) meets this requirement
with the protected operations alone. Silver excludes `Elaborate_Body`.
Each signature introduces one unique nonoverloaded name in its scope. Package
functions have read-only scalar parameters
and scalar results; procedures have scalar `in`, `out` and `in out` parameters.
`package_formals` is a nonempty semicolon-separated list of
`name : mode package_scalar_mark`, with one name, an explicit `in`, `out` or
`in out` mode, and no default per formal; function formals use only `in`.
Zero-formal routines omit the entire parenthesized parameter list. Their calls
use `P.Read` and `P.Reset;`, never `P.Read()` or `P.Reset()`.

Every signature has exactly one body completion, in the same order as the
signatures. Name, routine kind, formal names, modes, subtype identities and result
subtype must match, ignoring ASCII case where Ada does. Equal bounds do not
permit substituting a different subtype name in a completion. Extra private
helper routines, forward calls and recursion are excluded. An internal call to
an ordinary package routine uses an unqualified name for an earlier completed
routine, including in unreachable statements and empty loops. This source order
gives a finite call chain without requiring a separate recursive-call proof.

An ordinary package function completion may use a block body or the Ada
expression-function alternative `function F (...) return R is (E);`. Existing
zero-formal functions omit the formal list in either form. Expression bodies
have no local declarations and retain matching specification signatures,
completion order, result checks, visibility, state reads and full-domain
assurance. Expression-function definitions in package specifications remain
excluded; specifications retain their explicit signature/body-completion shape.

Ordinary package routine bodies use scalar local declarations, assignments,
conditions, finite counted loops and the existing scalar return rules. They may
refer to visible package constants, subtypes and ordinary private state.
Capture and formal values are bound before local initialization. Each body
is checked over the full domains of its state and formal parameters, even
if Main never calls it. Initial state values and earlier calls cannot
narrow those domains.
Typed function calls occur throughout the existing scalar expressions and pure
conditions, including terminal returns, expression-function bodies, local
initializers, guards, arithmetic, loop bounds, output-prefix RHSs and nested
actuals. Main also permits them in its existing Image/String/Character and array
consumers. An Integer result contributes its full declared interval; a Boolean
result establishes no predicate facts. Calls, including zero-formal calls and
singleton results, remain non-Ada-static. Package-routine local initializers may
call earlier completed functions over the already bound formals and captured
state; locals capture concrete values freshly on each invocation. This does not
permit calls in package constant/private-state object elaboration.
Functions may read private state, may not write it, and cannot call procedures,
including stateless procedures. Procedures may write
private state and writable formals under the same complete initialization and
range rules as scalar procedures. Each `out` formal has one leading assignment
in declaration order. Every prefix RHS is checked in the same pre-output frame
and cannot read any `out` formal, including one initialized earlier in the prefix.
Ordinary body analysis then starts writable formals at their full declared ranges.
Package procedures may also use the runtime effects above after that prefix,
under the package body's own runtime contexts. Functions remain effect-free.

The checker derives each routine's possible state reads and writes, including
every call-bearing expression position, local initializers, nested actuals,
transitive earlier calls and syntactically present dead arms and empty loops.
Explicit actuals and implicit state accesses must satisfy the writable-alias
rules: a writable location cannot alias another input or output involved in the
same call. After a call, possibly written locations regain their full declared
ranges; a prior guard cannot justify an operation on state the callee may have
changed. Read-only state retains applicable facts. Hidden state remains private
to the package; Main cannot name it directly.

In a finite package application Main may import the application package in
grouped or separate `with` clauses, with repeated references to the same
package allowed. It can additionally use
the existing runtime contexts and argument shell. `Silver_IO` is needed when an
I/O operation is used, not merely to call a package. Exported constants, subtype
marks and calls use qualified names `P.Name`; `use P` is excluded. The package
identity hides a same-named use-visible runtime operation: a package named
`Put_Line` requires the qualified `Silver_IO.Put_Line` spelling. The same rule
applies to `Put`, `First_Or_Default`, `Input_Is_Valid` and `Reject`, including
argument initialization. Qualified runtime calls retain their existing rules.
The package
identifier cannot be hidden by a Main declaration or loop binder in this initial
fragment. Existing closed Main-local callables may use qualified exported subtype marks,
but cannot read package constant values, call package routines or capture state.
Their closed initializers may call earlier Main-local functions only over the
already permitted literals, earlier locals and type metadata; formals, outer
objects and package values/calls remain excluded there. Main itself and
package routines may use those constants. Other existing Main constructs retain
their rules.

Package arrays, Character/String package interfaces or state, package private
parts and private types, nested/child/generic/renamed packages, additional
application dependencies, effectful package functions, author contracts and
other pragmas are excluded. These are the
current scalar-package scope limits. They bound multiunit identity, ordered
elaboration and shared scalar-state composition to one application package.

All selected package and Main entities, including unused routine bodies, are
proved and audited. A successful Main-only report is insufficient. The compiler
uses its existing modular procedure/function policy with inlining disabled for
package applications, and compiles the original unit sources without flattening
or adding author annotations.

#### Library-level protected scalar object

The protected package form permits one shared object of an anonymous type. The
package specification and body use these alternatives to their ordinary
declaration lists. The existing byte, expression and operator budgets apply
across the same three author units.

```text
protected_package_spec_items ::= (package_integer_subtype | package_constant)*
                                 "protected" object_name "is" package_signature+
                                 "private" protected_component+
                                 "end" same_object_name ";" package_signature*
protected_component ::= name ":" package_scalar_mark [ package_integer_constraint ]
                        ":=" component_literal ";"
component_literal ::= [ "+" | "-" ] integer_literal | "True" | "False"
protected_package_body_items ::= "protected" "body" same_object_name "is"
                                 protected_operation_body+ "end" same_object_name ";"
                                 package_state* package_completion*
```

The component literal must match the declared scalar kind and lie in the
declared domain. A Boolean literal must still name the predefined value at
the declaration site. An earlier declaration that hides `True` or `False`
prevents that spelling from serving as a component literal. The optional
range is a static, nonempty Integer range.
The private cells take their initializer values at specification elaboration.
Each `protected_operation_body` is a block completion of the corresponding
signature, in declaration order. It repeats the matching header, followed
by `is`, any local declarations, `begin`, the statements and `end Op;`
with the operation's name. Protected functions require this block form.
The object name must differ from the enclosing package name and all earlier
exports. Operations and cells share a scope. Their names must differ from each
other, the enclosing package name and the protected object name. Within
the object a member may hide an earlier exported constant or subtype.
An operation may read an earlier exported scalar constant that is still
visible. An operation's formals and locals may hide a cell but cannot
repeat the package name. Only the object's operations can access its cells.

Ordinary package declarations follow their own scope's visibility and
uniqueness rules. An ordinary routine may share a name with an operation,
and ordinary body state may share a name with a cell.

Each operation starts from the full declared domains of its cells and readable
formals. It may declare initialized scalar locals. Its executable statements
are null statements, bare-scalar assignments and scalar conditionals. A
procedure initializes each `out` formal in declaration order using the
ordinary output-prefix rules. It may write its own cells and writable formals.
A function preserves every cell and ends with a single outer scalar return.
All parts of the operation are call-free, including local initializers,
conditions and return expressions. Loops are excluded even when empty.
These restrictions bound lock depth to one and keep a protected action
finite and free of potentially blocking operations.

In the finite protected package form, Main invokes a public operation as
`P.N.Op`. An ordinary procedure in package `P` uses `N.Op`. A procedure call
is a standalone statement after any output prefix. A getter call occupies the
whole right-hand side of an assignment to a
writable bare ordinary scalar, including an `out` initialization in an
ordinary package procedure. Parenthesizing the getter or using it in an
initializer, guard, arithmetic expression, return or nested actual is
excluded. Ordinary functions and Main-local routines cannot call protected
operations. Each call takes its own snapshot. Actuals and copy-back follow
the scalar parameter, range and alias rules. For example,
`X := P.N.Read;` captures a value on which a later guard may rely. A second
call starts with the full result domain.

The finite form has one environment task. For proof and compilation the
compiler enforces the Ravenscar restrictions and policies through
[the Jorvik profile and seven explicit restrictions](docs/protected-objects-report-capacity.md#producer-and-audit).
It selects sequential partition elaboration. The object uses
Ada's default ceiling. The counter, two-field mailbox and Singleton exercise
this scope.
[Admission, runtime assumptions and controls](docs/protected-objects.md) ·
[Tasking scope and plan](docs/ravenscar-tasking-plan.md#ordered-increments-and-completion-boundaries)

#### Static tasks and persistent protected calls

This alternative uses the same three original files, package naming rules
and shared 4,096-byte and 63-operator limits. The specification and body
use the task alternatives together. The specification starts with `package`
and the untimed body starts with `package body`. The
[periodic alternative](#periodic-worker-and-absolute-delay) changes
the body context and one worker body together. The
[scalar alternative](#scalar-worker-computation) replaces both item
lists and keeps the untimed body context. The following one-call
rules describe the parameterless form. Main has exactly one `with` clause
naming that package, the required pragma, and one `null;` statement.

```text
task_package_spec_items ::= "protected" object_name "is"
                            task_procedure_signature [ task_procedure_signature | entry_signature ]
                            "private" protected_component+ "end" same_object_name ";"
                            task_declaration [ task_declaration ]
task_procedure_signature ::= "procedure" operation_name ";"
entry_signature ::= "entry" operation_name ";"
entry_completion ::= "entry" same_operation_name "when" private_boolean_name "is"
                     protected_locals "begin" protected_statements
                     "end" same_operation_name ";"
task_declaration ::= "task" task_name ";"
task_package_body_items ::= "protected" "body" same_object_name "is"
                            protected_operation_body [ protected_operation_body | entry_completion ]
                            "end" same_object_name ";" task_body [ task_body ]
task_body ::= "task" "body" same_task_name "is" "begin"
              "loop" same_object_name "." operation_name ";" "end" "loop" ";"
              "end" same_task_name ";"
task_main ::= "with" package_name ";" "procedure" "Main" "is" spark_pragma
              "begin" "null" ";" "end" "Main" ";"
```

The one or two single task declarations create one object each. The bodies
match their declarations in order, including the closing identifiers. Task
names follow the ordinary identifier rules, differ from the package and
protected object names and from one another, and exclude `Integer`,
`Boolean`, `True` and `False`. All name matching and exclusions ignore
ASCII case. Each untimed task body has one unlabelled, unconditional loop containing
the direct call shown, without actual arguments or parentheses. Both
workers may use the same procedure in a one-operation object.
Each declared operation has at least
one worker. The one-object and two-worker bounds give a fixed set of call
sites and a single lock.

The protected scalar component and operation rules apply in an empty
package export environment. Private cells are initialized Integer or
Boolean variables. Integer constraints and initializers follow the
protected component rules. The parameterless completions appear in signature
order and repeat each declaration's kind and name. In `entry_completion`,
`protected_locals` and `protected_statements` have the same rules as the
declarations and statements of a parameterless protected procedure. An action may declare fresh initialized scalar locals
and execute null statements, scalar assignments and scalar conditionals.
Every action is checked over the full declared cell domains, including
states established by its peer. Only private cells carry shared application
state across calls. The closed grammar excludes ordinary package exports
and routines, package-body state, getters, task entries and task types.
It also excludes an ordinary procedure acquiring an output-prefix result
in the presence of a worker.

The same compiler-owned configuration enforces the Ravenscar requirements
and sequential partition elaboration for proof and compilation. The object
and tasks use Ada's default ceiling and priority rules. Library
elaboration initializes the private cells before
activation. A worker can run during activation of its peer. The
environment enters Main after activation completes and waits for the
dependent tasks when Main returns. Since every worker loops indefinitely,
the partition stays active under the documented runtime assumptions. It
produces no application output and reads no command-line arguments.

A protected action has exclusive access until release. A direct call runs
on the acquired state or waits as described below. The safety guarantee covers every
permitted finite prefix, including arbitrarily long waits. Progress depends
on scheduling and lock acquisition. Each worker needs its own
nontermination and ceiling witnesses at its declaration, including workers
that share a target. The [execution and evidence account](docs/static-tasks.md)
gives the trusted runtime assumptions and distinguishes bounded observation
from universal safety.

##### Protected entry barriers

The optional entry must follow one procedure. There must then be two
workers, one per operation in either order. The entry caller can have
only one call outstanding. Main never calls the object, no wrapper can
call it, and neither operation can call another operation, wait or requeue.
The finite package form excludes entries.

The barrier names one private Boolean component of this object. Resolve
it before entering the body, even if a local hides the name there.
A literal, selected name, parenthesized name or compound expression is
outside this grammar. The component's initializer sets the first value.
Either body can change it. Check the body on the entire component domain,
including states in which the barrier is false.

Evaluate the barrier under the lock. If true, execute the entry body.
If false, queue the call, leave the state unchanged and release the lock.
The caller waits without making another call. At the end of a procedure
body, test a queued call on the updated state. If the barrier is now true,
execute the entry body on that state before releasing the lock. The call
still belongs to the waiting worker. No other acquisition can observe an
intermediate update. If the barrier remains false, release the lock with
the call still queued. A call can remain queued indefinitely. The queue
has room for one caller and carries no argument values.
[Mailbox and service rules](docs/protected-entries.md)

##### Scalar worker computation

This untimed alternative uses the same specification, body and null
Main shells, source budgets, compiler configuration and activation rules.
The protected object has three operations. One ordinary function and
two task declarations follow it. In this grammar the names stand for
identifiers chosen by the author. Repeated occurrences of a name must
match, ignoring ASCII case. Formal names are local to their own routine.

```text
scalar_worker_spec_items ::= "protected" O "is"
                             "procedure" Feed ";"
                             "entry" Take "(" X ":" "out" "Integer" ")" ";"
                             "procedure" Publish "(" Y ":" "in" "Integer" ")" ";"
                             "private" protected_component+ "end" O ";"
                             "function" F "(" Z ":" "in" "Integer" ")" "return" "Integer" ";"
                             ( "task" A ";" "task" B ";" | "task" B ";" "task" A ";" )
scalar_worker_body_items ::= "protected" "body" O "is"
                             protected_operation_body scalar_entry_body protected_operation_body
                             "end" O ";" scalar_worker_function
                             ( feeder_body computing_body | computing_body feeder_body )
scalar_entry_body ::= "entry" Take "(" X ":" "out" "Integer" ")"
                      "when" private_boolean_name "is" protected_locals "begin"
                      protected_statements "end" Take ";"
scalar_worker_function ::= "function" F "(" Z ":" "in" "Integer" ")" "return" "Integer" "is"
                           { function_local } "begin" { function_statement }
                           "return" integer_expression ";" "end" F ";"
feeder_body ::= "task" "body" A "is" "begin"
                "loop" O "." Feed ";" "end" "loop" ";" "end" A ";"
computing_body ::= "task" "body" B "is" R ":" "Integer" ";" V ":" "Integer" ";" "begin"
                   "loop" O "." Take "(" R ")" ";" V ":=" F "(" R ")" ";"
                   O "." Publish "(" V ")" ";" "end" "loop" ";" "end" B ";"
```

Complete the operations and tasks in declaration order. Apply the
[protected operation rules](#library-level-protected-scalar-object),
including full-domain checks, the output initialization prefix for
`X`, and the ban on calls inside actions. The entry uses the
[Boolean barrier and service rules](#protected-entry-barriers).
The formal `X` must leave the barrier name visible. Resolve the barrier
before the entry's locals enter scope. No other package state or
exports are present. The [ordinary package function](#bounded-library-packages)
has a loop-free block body, initialized scalar locals, scalar assignments,
tests and a final return. The input formal `Z` is bound before local
initialization, so a local initializer may read it. The function must
work for every Integer, with no callees, protected access, shared reads
or writes, or runtime effects.

The two task names obey the usual task exclusions and differ from
`F`. The two distinct private names obey the same exclusions and differ
from both tasks and `F`. They have no initializers. Each iteration uses
exactly the three statements shown, with positional bare names and the
full Integer type throughout. A completed entry supplies `R` before
its first read. The function sets `V` before the call to `Publish`.
No value from an earlier iteration can supply either operand.

There is still only one possible queued caller. Its outstanding call
keeps its own result storage until service has completed. Immediate or
queued service writes the output under exclusion. The worker copies
the completed result back outside the action and computes privately.
It may wake while the servicing task is still releasing the lock.
Publication must acquire the object afresh and acts on the state at
that acquisition. Other offers can intervene. A call may wait forever.

##### Periodic worker and absolute delay

The specification declares one parameterless protected procedure and
its caller. It may also declare one protected entry after the procedure
and one additional task calling that entry. Both tasks must then appear
once, in either order, with their completions in the same order. The
[entry rules](#protected-entry-barriers) apply. Only the procedure caller
is timed. The entry caller retains the ordinary `task_body` above.
Keep the same protected operation rules, shared bounds and null Main.

In this alternative alone, the package body has the single context clause
`with Ada.Real_Time;` before `package body`. Replace the procedure
caller's `task_body` by the following sequence, where `T`, `Gate` and `Signal` stand for the
declared worker, object and procedure. The two occurrences of `T` must
match. The package, object and all worker names also exclude `Ada`, `Period`
and `Next` to prevent hiding.

```ada
task body T is
   use type Ada.Real_Time.Time;
   Period : constant Ada.Real_Time.Time_Span := Ada.Real_Time.Milliseconds (100);
   Next : Ada.Real_Time.Time := Ada.Real_Time.Clock;
begin
   loop
      if Next <= Ada.Real_Time.Time_Last - Ada.Real_Time.Seconds (15811200) - Period then
         Next := Next + Period;
         delay until Next;
         Gate.Signal;
      end if;
   end loop;
end T;
```

Replace `100` with any decimal numeral from `1` through `2147483647`
without leading zeros or separators. The local names, qualified names,
operators, order and numeral `15811200` are fixed. The usual ASCII case
and trivia rules apply. Keep each `:=` and `<=` contiguous. The two
subtractions and addition count toward the shared operator limit. No
other use of the clock package, time types or delay is admitted.

The worker samples the clock once during activation. Each successful guard
advances the previous deadline by one period and waits for that absolute
time **outside** the protected action. An already due deadline needs no
further passage of time. Late workers retain every intervening deadline
in the sequence, processing one per iteration as execution permits. There
is no deadline, fairness or bounded-lateness guarantee.

With a waiting peer, the producer can contend for the lock after its
delay. It cannot start its next iteration until the protected call
and any resulting queued service finish. Service still belongs to the
entry caller. Exhaustion stops further producer calls. The other worker
may continue on an open barrier or remain queued forever. A signal can
coalesce with one already pending in the [mailbox sample](samples/periodic_mailbox/).

On Linux x86-64 the last usable target is `Time_Last` less 15,811,200
seconds. Equality in the guard permits the last increment. On a false
guard, the worker permanently repeats the test without updating, waiting,
calling or producing output. This can consume a CPU. The fixed margin
accounts for GNAT's own wait arithmetic. The [clock and service
contract](docs/periodic-workers.md) specifies the time base, service
failures and platform assumptions.

### Named scalar argument associations

Calls of the admitted functions and procedures, including mixed scalar/array
signatures, accept fully positional actuals, fully named actuals in any order,
and a positional prefix followed by
a named suffix. A positional actual binds the next formal in declaration order.
Once a named association appears, every remaining actual must be named. Each
formal is supplied exactly once; unknown, duplicate or missing selectors are
rejected. A named selector cannot repeat a formal already supplied positionally.

The selector before `=>` names a formal of the selected callee, comparing whole
identifiers without ASCII case distinctions. It does not resolve as a caller
variable, even if a caller declaration has the same spelling or a different
type. The two characters of `=>` are contiguous; ordinary comments and
whitespace may surround the token. The expression or writable name after it
is the actual's payload and follows the existing rules for that formal's kind,
mode and range. Defaults and omitted actuals are not admitted.

All payloads use the same incoming caller state. Named ordering supplies no
evaluation-order guarantee and does not allow one actual's facts to justify
another. Procedure alias checks inspect payload reads and writable targets;
selector labels are not reads. Each output update remains paired with its
selected formal, and all existing nonaliasing and copy-back requirements apply.
The compiler proves and compiles the original source, including its association
order, without replacing it with positional source.

```ada
Result := Subtract (5, 3);
Result := Subtract (Right => 3, Left => 5);
Result := Subtract (5, Right => 3);
```

The function in [Named parameters](samples/rosetta_named_parameters.adb) makes
these bindings observable. The same association syntax applies to existing
procedure `in`, `out` and `in out` formals, subject to their unchanged payload
and alias rules.

### Character objects and fixed-bound String indexing

A Character literal is an apostrophe, one printable ASCII byte (32 through 126),
and an apostrophe. The apostrophe character itself is written as three consecutive
apostrophes, `'''`. Space, double quote and operator characters retain their byte
values; their contents are not operators or comments. No escape notation, Unicode,
Character conversion, Character attribute or Character subtype is admitted.

```text
character_expression ::= character_literal | initialized_character_name
                       | fixed_bound_string_name "(" scalar_expression ")"
                       | "(" character_expression ")"
```

A Character object has the visible predefined type `Character`, a required
initializer and optional `constant`. It stores a snapshot of the initializer's
one-byte value. The same declaration and scoped hiding rules apply as for other
objects. `Character` is not reserved, but a declaration with that name hides the
type mark, including in its own initializer. Character values cannot be used as
Strings, Integer operands, output arguments or concatenation operands.

An indexed prefix must name a visible initialized String whose actual first and
last bounds are known at declaration elaboration. The subscript uses the ordinary
Integer expression rules, including permitted Integer-array reads. Its inferred
interval must be nonempty and contained in those actual bounds. This rule also
applies in unreachable arms and empty loops, because the pinned frontend can
reject predictable static index errors there. A length guard on an input-dependent
String does not admit indexing: general dynamic-length indexing is outside this
increment. A null String consequently has no admitted indexed read or write.

A Character literal or name costs one expression leaf. An indexed read costs
one prefix leaf plus every scalar subscript leaf. Parentheses add no leaves;
each Character expression has at most 64 leaves. Arithmetic in subscripts shares
the program's 63-operator budget.

Character comparisons admit `=`, `/=`, `<`, `<=`, `>` and `>=` with predefined
Character ordering. At least one operand, possibly parenthesized, must be a typed
Character name or indexed String read. Two unqualified literals are excluded
because the pinned Ada frontend cannot resolve their type. Both operands are
checked in the incoming flow. Neither outcome adds byte-equality, ordering,
Integer or String/input facts; a comparison can appear wherever the existing
Boolean condition grammar permits it.

Character assignment requires a visible mutable Character target and evaluates
its RHS before replacing that one value. Indexed String assignment requires a
visible mutable fixed-bound String, an admitted subscript and a Character RHS.
Both the target index and RHS read the incoming store. The write replaces exactly
one element, preserving the target bounds, length, other elements, other objects
and earlier snapshots. The indexed target and RHS each have an independent
64-leaf limit. Constants, hidden outer names and loop binders cannot be targets.
Both assignment forms preserve existing Integer and String/input flow facts.
Slice assignment targets, Character concatenation and resizing are excluded.

The [append](samples/rosetta_string_append.adb) and
[prepend](samples/rosetta_string_prepend.adb) samples compose these existing rules
with initialized fixed-size buffers, a logical length and counted Character
stores. One capacity guard precedes the entire literal copy or reverse shift;
refusal prints `full` and leaves the buffer and length unchanged. Prefix output
follows `end if;`, so its nonstatic endpoint obeys the slice rules below.
[Repeat a string](samples/rosetta_repeat_a_string.adb) copies `ha` five times in
20 initialized cells, with count domain `0 .. 10`. These examples add no
String parameter, resizing or Character conversion rule. The
[capability record](docs/bounded-string-building-samples.md) distinguishes
application evidence from the retained universal assurance.

### Fixed-size Integer arrays

The ordered Main declaration region admits named constrained types and initialized
named or anonymous one-dimensional Integer-array objects:

```text
integer_array_type        ::= "type" name "is" "array" "("
                              static_scalar_expression ".." static_scalar_expression
                              ")" "of" integer_subtype_mark ";"
named_integer_array_declaration ::= name ":" [ "constant" ]
                              earlier_named_integer_array_type
                              ":=" integer_array_aggregate ";"
integer_array_declaration ::= name ":" [ "constant" ] "array" "("
                              static_scalar_expression ".." static_scalar_expression
                              ")" "of" integer_subtype_mark ":=" integer_array_aggregate ";"
integer_array_aggregate   ::= "(" scalar_expression "," scalar_expression
                              { "," scalar_expression } ")"
                            | "(" static_scalar_expression "=>" scalar_expression ")"
indexed_integer_component ::= integer_array_name "(" scalar_index_expression ")"
scalar_index_expression   ::= scalar_expression excluding all Integer and Boolean
                              array component reads recursively
```

`scalar_index_expression` reuses `scalar_expression` and its recursive
productions, excluding Integer and Boolean array component reads throughout the
expression, including Boolean conditions in every nested function actual. This
mode concerns actual expression reads, not component reads within an already
checked callee body.

Both index bounds must be Ada-static, fit Integer and form a nonempty range.
Each anonymous object declaration creates its own Ada array type. Components use the
full predefined Integer range or the range of an earlier visible named Integer
subtype, according to the component mark. A named type has its own declaration
identity; two declarations remain distinct even with identical bounds and
component marks. A named object uses that type's bounds and component range.
Unknown, later and wrong-kind type names are rejected. Types may be unused and
need no object. They share Main's case-insensitive declaration namespace; formals
and locals cannot collide with an earlier named type, while loop binders may hide
its spelling. Ordered type metadata remains visible in closed callable bodies
without exposing Main objects.

Every named type's cardinality is computed in wide arithmetic and must satisfy
`1 <= H - L + 1 <= 2048`, even for an unused type. Both endpoints retain the full
signed Integer domain, including negative and non-1 lower bounds. This is an
explicit per-type Silver scope limit: its ceiling matches the existing maximum
stored-cell pool and ensures materializable, Integer-valued length. It does not
charge formal lengths against that pool or impose a collective formal-cell limit.
Named types of Boolean or Character components, inline component constraints,
multiple dimensions, null arrays and dynamic index bounds are outside this
fragment. These are Silver scope restrictions, not Ada requirements.

Initialization is mandatory and explicit. Arrays of at least two elements use
exactly one positional expression per component, in increasing index order.
A one-element array uses one named association whose Ada-static choice equals
its sole index; `(E)` alone is an ordinary parenthesized expression, not an
array aggregate. `others`, range choices, mixed associations, brackets and
aggregate expansion are excluded. Extra parentheses around the entire aggregate
are also outside this fragment: the bounded aggregate reader handles the two
listed outer forms directly. Ada permits additional aggregate forms; these
exclusions keep this initial reader and its correspondence argument small.
Every component expression passes the usual Integer intermediate checks and
infers an interval wholly within the declared component range. The declaration
analysis retains one interval per cell, preserving exact singleton cells even
when a different cell has a nonsingleton call result. Runtime initialization
stores that execution's actual values separately from these admission intervals.
Expressions can read earlier declarations, including earlier array components;
self, cyclic and forward references remain excluded. There are no side effects
inside an initializer expression. Subsequent component writes do not change
earlier scalar, String or array snapshots.

Explicit components bound storage through the existing complete-source limit:
each uses an expression byte and a distinct comma or closing delimiter, so all
arrays' components together fit within `floor(source_bytes / 2)`, at most 2048.
The implementation compares the wide-arithmetic index cardinality with the
explicit component count before using an element-table offset. This storage
capacity is derived from source syntax. Named types additionally have the explicit
per-type cardinality limit above; only initialized objects consume stored cells,
while read-only formal metadata does not duplicate their components.

A visible array component is an Integer atom wherever ordinary scalar
expressions occur: later initializers, arithmetic, comparisons, Image, assignment
values and, for mutable arrays only, counted-loop bounds. A subscript uses the existing scalar grammar with
array reads excluded; therefore `A((I + 1))` is permitted when its interval is
safe, but `A(B(I))` and `A(F(B(I)))` are outside this fragment. Static bounds queries are scalar index atoms,
so `A(A'First)` is permitted and is not a nested component read. Every inferred
subscript
interval must be nonempty and lie inside the declared index range, including
in unreachable arms and empty loops. This also preserves frontend acceptance:
the pinned GNAT frontend rejects some out-of-range subscripts even in dead
arms or null loops, including a null loop range wholly outside the array bounds.
Silver applies one uniform interval rule rather than tracking which unreachable
shapes the frontend accepts; the rule also excludes some Ada-legal shapes.
Static illegal expressions remain excluded.
The array name and all subscript operands count toward the enclosing scalar
expression's 64-operand limit; arithmetic shares the existing 63-operator budget.

Declaration checking reads the retained per-cell initializer intervals,
including exact singleton cells; runtime elaboration captures concrete values.
In the
body, every array read contributes the declared component interval, including
reads from constant arrays. `of Integer` retains the full Integer interval;
`of S` contributes S's declared range. Array elements receive no per-element flow refinement.
This conservative body rule keeps array-cell facts independent of scalar guards,
component writes and loop composition; tracking individual cell values through
control flow is outside this fragment.
An indexed read is never Ada-static; a constant initialized from `A(1)` is a
snapshot, possibly abstracted by a nonsingleton interval, and cannot supply a
static range endpoint or guard threshold.
Scalar guards can establish a safe index interval, but a comparison of an array
element does not narrow a later read of that element.

An indexed assignment has the form
`A(scalar_index_expression) := scalar_expression;`. Only visible mutable Main
array objects, named or anonymous, can be targets. Array formals and their
components are immutable. The index passes the same check as a read, and the RHS
must have a
nonempty inferred interval contained in the declared component range, with every
intermediate fitting Integer. Both use
the incoming state; the assignment replaces precisely the selected component.
Other elements, array bounds, scalar-flow facts, String/input facts and earlier
snapshots are preserved. Array writes carry across loop iterations. Loop bounds
are captured on entry, including bounds read from arrays, and later writes do
not alter that iteration sequence. Empty loops preserve the entire store.

Array names share declaration uniqueness and operation/type hiding with String
and Integer names. A scoped loop index or element may hide an array. The new
binder's name is unavailable in its own bounds or iterable specification. Array
names are not general expressions: whole-array assignment, copying, comparison,
slices and concatenation are excluded. Whole-array names occur
only as the selected read-only actual or existing constant-object iterable forms;
copying components explicitly through checked reads and writes is permitted.
Subprogram-local array objects, array results and array `out`/`in out` formals
remain excluded.

### Static Integer-array bounds queries

```text
integer_array_bound_query ::= integer_array_query_prefix "'" ( "First" | "Last" | "Length" )
integer_array_range       ::= integer_array_query_prefix "'" "Range"
```

A prefix is a simple visible named constrained Integer-array type, its initialized
constant or mutable object, an array `in` formal, or an existing anonymous
Integer-array object. Ordinary ordered visibility, closed callable frames and
name hiding apply. Boolean arrays, wrong-kind names, component prefixes, explicit
dimensions such as `A'First(1)` and other attributes are excluded.

For fixed bounds `L .. H`, `'First` returns `L`, `'Last` returns `H`, and `'Length`
returns `H - L + 1` computed in wide arithmetic. These scalar queries are Ada-static
on types, objects and formals, independent of mutability and component values
(Ada RM 4.9 paragraphs 8 and 32). Each is one operand and zero operators. They
are scalar atoms in every existing scalar/static expression context, including
bounds, subscript expressions, singleton aggregate choices, predicates and scalar
actuals, subject to that context's ordinary checks and visibility.

`'Range` denotes `L .. H` only as a counted-loop range; it is not an Integer
expression or component read. `for I in [reverse] A'Range` and the type/formal
variants retain the existing captured bounds, finite iteration, range-mask and
hiding rules. A binder cannot resolve to its own spelling in its specification.
Local initializers precede incoming formals: visible type queries may occur there,
whereas formal queries become available at body entry.

### Fixed-size Boolean arrays

```text
boolean_array_declaration ::= name ":" [ "constant" ] "array" "("
                              static_scalar_expression ".." static_scalar_expression
                              ")" "of" "Boolean" ":=" boolean_array_aggregate ";"
boolean_array_aggregate ::= "(" condition "," condition { "," condition } ")"
                          | "(" static_scalar_expression "=>" condition ")"
```

Bounds are an Ada-static, nonempty Integer range. A positional aggregate has
exactly one Boolean expression for each element, in ascending index order; the
named form is admitted only for a singleton array, with its exact static index.
All expressions read the same incoming declaration store before the new array
becomes visible. Earlier initialized Boolean objects and array components may
supply values, alongside the existing condition forms. Each value is stored
independently; later writes to a source object do not change these snapshots.
Typed calls may occur in components; declaration analysis uses sound intervals
and Boolean information, preserving exact call-free values where applicable.

The component mark must resolve to predefined `Boolean`. An earlier named
Integer subtype named `Boolean` instead selects the Integer-array rules. A
Boolean array cannot itself be named `Boolean`. Other predefined names and
operations follow the existing declaration and loop hiding rules, including
hiding in the new object's own initializer. Integer and Boolean arrays share
the existing source-derived descriptor and component-storage limits.

A Boolean indexed read is `A(scalar_index_expression)` and may appear in any
Boolean initializer, Boolean assignment RHS or condition. Its index contains
no array read, including inside nested call actuals, has a nonempty inferred Integer interval and lies wholly within
A's declared bounds. The index rule applies in unreachable arms and empty
loops as well: the pinned frontend can reject statically invalid subscripts
there, and Silver uses one conservative rule for all such paths. The prefix
plus the index's operands must fit the 64-operand limit; subscript arithmetic
shares the existing 63-operator budget. No new whole-condition operand limit
is imposed.

An indexed write is `A(scalar_index_expression) := condition;`. A must be a
visible mutable Boolean array; the index and RHS read the incoming state. The
write replaces exactly the selected Boolean cell and preserves all other
values, array bounds and existing scalar and String/input facts. Writes carry
across iterations of existing loops. Reading a stored component never recovers
facts about the condition that produced it; for example, a stored `N /= 0`
does not justify division by N. Checking each initializer and RHS still follows
the ordinary eager and short-circuit condition rules.

This fragment deliberately excludes `others`, general named associations,
parentheses around a whole aggregate, Boolean range constraints, Boolean
array iteration and whole-array assignment, comparison, copying, slices,
concatenation or attributes. These are Silver scope limits for explicit bounded
initialization and component operations, not Ada restrictions. Boolean values
cannot be used as Integer, Character or String expressions. Existing Integer
array iteration and counted loops can contain Boolean component reads/writes.

### Scoped finite for loops

```text
for_loop ::= "for" index_name "in" [ "reverse" ]
             ( scalar_expression ".." scalar_expression | integer_array_range ) "loop"
             statements "end" "loop" ";"
```

A counted-loop bound cannot read a constant-array or read-only array
formal component, including within a larger arithmetic expression or any nested
function actual. Static
Integer-array bounds queries remain admitted. Mutable-array components, scalar
snapshots taken in earlier declarations, and constant-array `for ... of` iteration
remain admitted under their ordinary rules. This conservative Silver scope
restriction avoids pinned-frontend and proof-translation failures when constant
component values determine a loop range; it is not an Ada restriction.

Bounds are evaluated once on loop entry. A forward loop visits the inclusive
range in ascending order; `reverse` visits that same range in descending order.
Assignments to objects used in the bounds do not change that iteration sequence.
Each nested loop captures its bounds when entered. Scalar and String writes
carry across iterations and remain visible after the loop; only the scoped
index is removed on exit. An empty loop preserves both stores.
A lower bound greater than the upper bound gives zero iterations in either
direction. A body is nonempty and may contain any statement admitted in its enclosing scope, including
nested loops, choices, String and Integer assignments, output and argument-shell Reject.
The index is immutable and disappears on loop exit. Declarations stay before the executable body of Main or its function; `exit`, `while`, unconstrained loops and
explicit iteration steps are excluded.

Indexes may hide a String, an Integer or Boolean object, an Integer or Boolean array,
a named type or formal, an enclosing index, an enclosing
element or a use-visible operation. The index's own name is hidden in both bounds: an inner
`for I in 1 .. I` cannot use the outer `I`. Differently named enclosing indexes and elements
remain available, as in `for J in 1 .. I`. Sequential loops may reuse names.
Index names obey the identifier/reserved-word rules and cannot be `Silver_IO`,
or `Silver_Arguments` in an argument shell. Unlike ordinary declarations, an
index may be named `String` or `Integer`; `Integer` then hides the Image type
mark within the body. Qualified library calls remain available when an index
hides an unqualified operation.

For bound intervals `[a,b]` and `[c,d]`, the body index interval is `[a,d]`, or
empty if either bound interval is empty or `a > d`. The loop is definitely
nonempty when both intervals are nonempty and `b <= c`. Admission checks the
body once over this interval, without enumerating iterations or inferring
loop-carried scalar invariants. Infer and capture both bounds in entry flow
before widening every mutable scalar to its declared range for body analysis.
Retain entry immutable and outer-index facts, then append the new index identity
and its captured interval. A guard immediately inside the body may narrow that
iteration's reads. Preloop or earlier-iteration mutable facts cannot justify a
later iteration. Even a read-only, possibly executing loop loses mutable
precision.

An abstractly empty loop restores entry scalar flow. Every possibly executing
loop returns mutable intervals widened to their declared ranges, restores entry
immutable and outer-index facts, and removes its new index identity. Body-derived
outer-index refinements do not escape. The independent input/String transfer is
unchanged: an empty loop preserves entry path facts; a definitely nonempty loop
retains body exit path facts; an uncertain loop joins entry and body exit path
facts. Every String assignment preserves its object's fixed bounds. Finite
Integer ranges establish termination; the application proof configuration
disables loop unrolling.

More precise captured bounds can intentionally exclude an earlier admitted
source: after `X := 0`, `for I in 1 .. X loop R := I; end loop;` has an empty
index interval, so the retained nonempty assignment-RHS rule excludes it. A
contradictory guard does not waive this rule. There is no blanket claim that
scalar refinement preserves admission of every earlier source.

### Constant Integer-array iteration

```text
array_iteration ::= "for" element_name "of" [ "reverse" ]
                    constant_integer_array_name "loop"
                    statements "end" "loop" ";"
```

The iterable is one visible, existing named or anonymous constant Integer-array
object from the Main declaration region. The loop visits every component once, in increasing index
order, or decreasing index order with `reverse`. Its identity and bounds are
selected once on entry. The element denotes the actual component under Ada's
iterator semantics; the array is constant and no admitted operation can change
its components. No array snapshot or source rewriting is involved.

The scoped element is immutable and nonstatic. Its entry interval is the
declared component range: full Integer for `of Integer`, or the named subtype's
range for `of S`, independent of the particular initializer values. A guard
on its bare name may refine its reads in that iteration, under the existing
scalar-guard rules. It neither refines array cells nor supplies an Ada-static
threshold. Element facts do not carry into another iteration or escape the loop.

Element names follow the counted-loop index rules, including hiding outer
objects, indexes, elements and use-visible operations. The new name is hidden
in its own iterable specification: `for A of A loop` cannot select an outer
array `A`. A nested binder hiding the array's spelling does not change the
identity already captured by an enclosing iteration. An element named `Integer`
hides the Image type mark in its body. Sequential loops may reuse element names.

The nonempty body may contain every admitted statement, including either loop
form, guards, assignments to other mutable objects, output and argument-shell
Reject. Mutable scalar facts are widened before body analysis; entry immutable
and enclosing-loop facts are retained. On exit, mutable facts remain widened,
entry immutable and enclosing-loop facts are restored, and the element binding
is removed. Every admitted array is nonempty, so the independent String/input
flow keeps body exit facts. Writes to other objects carry across iterations and
remain visible after the loop.

Mutable iterables, assignment through an element, subtype indications, iterator
filters, slices, array-valued expressions and general iterators are excluded.
These are scope limits for this constant-array fragment. Source, expression and
operator limits are unchanged; there is no separate iteration-count limit.

### Standard Integer Image

`Integer'Image (scalar_expression)` is a String atom in ordinary initializers,
assignment values, comparison operands and output, including concatenations.
Its one positional scalar argument is mandatory; named association, other
scalar images and `Standard.Integer'Image` are excluded. It uses Ada's standard
decimal bytes: a leading space for nonnegative values, a minus sign for negative
values, then the decimal magnitude without leading zeroes. Zero is `" 0"`.
No trimming, replacement formatting or hidden application source is involved.
Typed Integer calls may appear at any nesting level in the argument. The
declared result interval determines admission length bounds; runtime Image uses
the actual returned value. A fixed String initializer still requires exact
inferred length and first/last bounds, even when its Image argument contains a call.

For value `v`, image length is one plus the number of decimal digits in `abs v`,
with zero having one digit. Signed 32-bit images therefore have lengths 2 through
11. For an interval, the maximum is the larger endpoint length; the minimum is
2 when the interval crosses zero, otherwise the smaller endpoint length. An
empty interval records no possible value, with zero Image length contributions.
Image is one String leaf; its scalar argument has its own sixty-four-leaf limit,
and all operators still share the source budget below.

### Common String expressions

Initialization, assignment, both operands of String equality/inequality, and output use:

```text
expression ::= atom { "&" atom }
atom       ::= L | initialized_string_name | "(" expression ")"
             | "Integer" "'" "Image" "(" scalar_expression ")"
             | fixed_bound_string_name "(" scalar_expression ".." scalar_expression ")"
```

A String expression has one through sixty-four leaves. A literal, name or Image
counts as one; a slice counts its prefix name and every scalar leaf in both
endpoint expressions. Each occurrence counts, including empty values and repeated names. Parentheses control grouping;
unparenthesized concatenation associates to the left. The catalogue's `association`
field for concatenation records this default; its separate parentheses flag
permits explicit grouping. There is no independent
parenthesis-depth limit beyond the complete-source bound. An indexed read has
Character type and cannot be a String atom. Other operators and implicit conversion
are excluded. References resolve to
initialized objects in the common declaration environment. The output may omit
an assignment target entirely.

A slice prefix follows the same fixed-bound String visibility rule as an indexed
read. Its endpoint Integer expressions must each infer a nonempty interval and
pass their ordinary arithmetic checks. For lower interval `[a,b]`, upper interval
`[c,d]` and prefix bounds `B .. E`, admission requires either `a > d` (every
possible slice is null), or `a >= B` and `d <= E` (every potentially nonnull
slice stays in the prefix). Additionally, `b - c <= 2147483647` must hold,
calculated in wide arithmetic. This bounds every possible inverted endpoint
separation so the pinned native equality expansion cannot overflow its signed
Integer endpoint subtraction. The rule applies before any slice consumer,
including copies and concatenations; ordinary null slices remain permitted.
Its length interval is
`max(0,c-b+1) .. max(0,d-a+1)`, calculated in wide arithmetic. Null slices retain
the requested inverted bounds, even outside the prefix; they are not rewritten
to `1 .. 0`. For example, `S (0 .. -1)` is null. Nonnull slices retain their
requested lower bound. Slices may be grouped, concatenated, compared, output
and assigned under the ordinary String length rules.

Both slice endpoints must be Ada-static in an `if`, `elsif` or `else` region,
including the conditions, and after any `and`, `or` or `xor` token since the
preceding semicolon in the current declaration or statement. Whole tokens count;
comments and String/Character literal contents do not. Closing `end if` leaves
its region, and a semicolon resets the Boolean-chain restriction. This uniform
Silver restriction prevents conditional frontend facts from turning admitted
nonstatic slice bounds into a native build failure, even in contradictory arms.
It deliberately also excludes some reachable slices that GNAT accepts. Outside
these contexts, endpoints may remain nonstatic under the interval rules above.

Concatenation retains a nonnull left operand's lower bound and has the sum of
the operand lengths. If the left operand is null, the result takes the right
operand's bounds, including its actual inverted bounds when both are null.
Grouping preserves Ada's corresponding intermediate bounds. A fixed-length
initializer must infer exact first and last bounds as well as exact length;
this makes subsequent indexing decidable from stored declaration metadata.
Whole-String assignment slides equal-length RHS bytes onto the target's unchanged
bounds. Strings with different lower bounds can therefore be assigned or compared.

Let `[M,N]` be the sum of the non-input length intervals: decoded literals,
fixed-length String names, slices and Image lengths. Let `K` count dynamic input-length
occurrences, including aliases, and `d` be the selected argument length. The
expression length lies in `[M + K*d, N + K*d]`; without a varying Image length,
`M = N` and this is the earlier exact affine length. Concatenation sums both
endpoints and counts occurrences with multiplicity.

Every expression and intermediate String must fit 4096 bytes. Admission always
requires `N <= 4096`, and requires `N + K*C <= 4096` for reachable evaluations,
where `C = 4096` in initializers and is the greatest currently reachable valid
input length in the body. Invalid input contributes length zero and is tracked
separately. Initializers require equal non-input endpoints and cannot borrow
later guards. Nonnegative operand lengths make the total bound cover every
intermediate concatenation.

Assignment requires both RHS length endpoints to equal the target's fixed or
symbolic length throughout the reachable input interval and at zero when invalid
input remains reachable. A varying image length cannot be assigned to a fixed
target merely because its maximum fits: an index from 9 through 10 has Image
lengths 2 through 3, so neither a two-byte nor a three-byte target is compatible.
An index from -9 through 9 always has Image length 2 and can use a two-byte target.

For a nonempty RHS and a static target of length `T`, both non-input endpoints
must be at most `T`, and both must equal `T` when `K = 0`, even in unreachable
arms. An Image over an empty index interval makes the expression unevaluated;
its other non-input contributions still count toward the 4096-byte limit and
its minimum retained contribution must fit a static target. Thus an empty-loop
assignment of `"too long" & Integer'Image (I)` to a one-byte target is excluded.
Names, types, mutability and static scalar legality remain checked everywhere.

The source has at most **63 operators shared by String concatenation and scalar
arithmetic**: every `&`, unary or binary `+`/`-`, `*`, `/`, `abs`, `mod` and `rem` across declarations,
range constraints, subscripts, slice endpoints, loop bounds, all statements and predicate
operands in every arm counts. Operator characters in String/Character literals and comments and a numeric exponent's `+` do not count.
Each whole `abs`/`mod`/`rem` keyword counts once. Copies, parentheses, comparisons
(including `/=`), Boolean logical operators and Image itself consume no operator
budget. Boolean literal/name leaves do not create a separate Boolean operand
limit; each embedded Integer, String or Character expression retains its own 64-leaf limit.
This explicit proof-work policy permits a maximal 64-leaf expression or the
same operator total distributed across positions. The expression and source
budgets do not bound iteration count, elapsed execution or total proof cost.
They are Silver resource policies, not Ada/SPARK restrictions or solver-time
guarantees; the [For loops and integers delivery](docs/for-loops-integers.md),
[bounded mutable Integer delivery](docs/bounded-mutable-integers.md) and
[mutable report-capacity record](docs/bounded-mutable-report-capacity.md) give
the associated report-capacity and validation evidence.

### Statement sequences and fixed-bound assignment

The ordinary static, argument and finite package forms use the following
nonempty statement sequences. The [local input form](#bounded-local-line-input)
has its own restricted statements and conditions.

```text
statements       ::= statement { statement }
statement        ::= basic_statement | string_choice | for_loop | array_iteration
basic_statements ::= basic_statement { basic_statement }
basic_statement  ::= "null" ";"
                   | procedure_call
                   | reject_name ";"
                   | mutable_name ":=" expression ";"
                   | mutable_character_name ":=" character_expression ";"
                   | mutable_fixed_bound_string_name "(" scalar_expression ")"
                     ":=" character_expression ";"
                   | mutable_integer_name ":=" scalar_expression ";"
                   | mutable_boolean_name ":=" condition ";"
                   | mutable_integer_array_name "(" scalar_index_expression ")"
                     ":=" scalar_expression ";"
                   | mutable_boolean_array_name "(" scalar_index_expression ")"
                     ":=" condition ";"
                   | output_name "(" [ "Item" "=>" ] expression ")" ";"
string_choice    ::= "if" condition "then" statements
                     { "elsif" condition "then" statements }
                     [ "else" statements ] "end" "if" ";"
```

`output_name` and `reject_name` are the corresponding qualified or unqualified
names under the context and hiding rules above.

The same sequence forms an argument-input body; its own predicates and rejection
calls must meet the path rules below. Reject is available only in that shell.
Statements execute in source order. Null does nothing. String assignment evaluates the
RHS using the current store, replaces the target's bytes and preserves its fixed
bounds and every other object's value. Only initialized mutable names are targets;
constants and the original argument binding cannot be assigned. Assignment
requires the interval endpoint compatibility above on every reachable input,
including equality established by a preceding String or Length predicate.
Static target restrictions also apply in dead arms, independently of operand
order and the frontend's dead-code simplification. Dynamic targets retain the
reachable-path equality rule.
Empty values and self-copy are legal. For example, inside `if Input'Length = 3`,
a variable initialized from Input can receive a three-byte static value. `:=` is one
contiguous token.

Integer assignment evaluates the RHS in the current scalar store and changes
only its target. The target must be a visible mutable Integer object; constants,
loop indexes, loop elements and hidden outer objects cannot be assigned, including in empty
loops or unreachable arms. Every RHS intermediate must fit Integer and its
whole inferred interval must be nonempty and lie within the target's declared
range. Requiring nonemptiness is a Silver frontend-acceptance restriction:
pinned GNAT still checks predictable assignment range errors in dead loop bodies
under `SPARK_Mode (On)`. Thus an assignment depending on an index whose inferred
interval is empty is excluded even when a particular instance would compile. Empty loops
may still contain assignments whose RHS has a nonempty interval. Infer the RHS
in incoming flow and check inclusion against the immutable declared range,
then replace only the target's current read interval with the inferred RHS
interval. Do not intersect the replacement with the target's old guard facts.
Thus `X : Integer range 0 .. 9 := 0` excludes an unguarded body update
`X := (X + 1)` initially, but permits it after `X := 0` or inside `if X < 9`.
A write to another scalar preserves X's facts. String writes preserve all scalar
facts; immutable scalar and String snapshots remain unchanged.
Existing input-length facts remain valid across scalar writes. Image reads in
the body use the current flow interval; equality to an earlier Image does not
create a persistent fact about a later live Image.

For example, snapshots remain unchanged across later updates:

```ada
with Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);
   Message : String := "Hello";
   Original : constant String := Message;
begin
   Silver_IO.Put_Line (Message);
   Message := "World";
   null;
   Silver_IO.Put_Line (Original & " / " & Message);
end Main;
```

There is no separate statement or output-count limit. The 4096-byte source limit
and existing expression/operator budgets still apply. Declarations stay in the
single ordered declaration region. The context-free null program remains exactly
the earlier null shell; a multi-statement body uses the output-capable context,
even if every statement is null or assignment.

Compilation cost can be substantial even without concatenation: a 4096-byte
program containing 800 assignments proved in 36.4 minutes with 8.89 GiB peak
process-group memory on the reviewer's Linux sandbox. Its Main report was
1,734,274 bytes of the historical 2 MiB application capacity. A 4095-byte argument-input
program with 769 assignments proved in 49.5 minutes with 9.99 GiB peak
process-group memory. Its 1,983,843-byte report leaves 113,309 bytes (5.4%) of
headroom. These are observations for those programs and host, not worst-case
bounds. A later review compiled the 4095-byte, 782-assignment argument-input
specimen: all 826 checks proved and its 2,013,253-byte report uses 96.0% of the
buffer, leaving 83,899 bytes (4.0%). The reviewer reported 33.6 minutes and
6.1 GiB peak memory while other probes ran; this is not a clean performance
benchmark or a universal report-size bound. The
Names and Calls review also completed a 4092-byte, 785-assignment specimen:
829 checks proved and its 2,020,723-byte Main report uses 96.4% of the buffer,
leaving 76,429 bytes (3.6%). The reviewer reported 32 minutes; no duplicate timing
run was made. The [Names and Calls capacity record](docs/names-and-calls.md#dense-assignment-review-evidence)
identifies that retained measurement. The
[Larger Expressions dense probe](docs/larger-expressions.md#dense-composition-and-report-capacity)
combines 758 assignments and 63 concatenations in 4096 bytes. It proved all
865 checks in 53.6 minutes, with 8.71 GiB sampled aggregate process RSS and a
2,065,005-byte Main report, leaving 32,147 bytes (1.5%) in the historical 2 MiB
buffer. This was a separate fresh-session probe, not production `silver compile`.
Review B1 later found a denser static-shell construction with only 0.28–0.29%
headroom; timing-dependent prover credits can exceed that margin. The
[capacity correction](docs/review-343c2f8-repairs.md#report-capacity-correction)
distinguishes the deterministic floor and measured credits. The
[report-capacity repair](docs/report-capacity.md) derived the earlier 16 MiB
allocation. The [fixed-array extension](docs/fixed-integer-arrays-report-capacity.md)
raises retained Main report storage to 32 MiB, accounting for repeated loop
initialization advisories within the same 4,096-byte source budget. The
[constant-iteration extension](docs/constant-array-iteration-report-capacity.md)
also accounts for shorter loop syntax and implicit component accesses within
that allocation. These specimens do not
establish a universal resource bound. The
[branch capacity assessment](docs/branches.md#bounded-5bc-capacity-assessment--2026-10-14)
records the specimen and smaller matching probe. The original
[capacity follow-up](docs/statement-sequencing.md#external-review-and-capacity-follow-up)
records the measured shapes, results and their limits.
Sufficient host resources and pinned-tool completion remain operational premises;
failed compilation of admitted source is still a defect, never nonmembership.

### Predicates and conditional statements

```text
condition        ::= relation { "and" "then" relation }
                   | relation { "or" "else" relation }
                   | relation { "and" relation }
                   | relation { "or" relation }
                   | relation { "xor" relation }
relation         ::= expression ( "=" | "/=" ) expression
                   | scalar_expression comparison scalar_expression
                   | character_expression comparison character_expression
                   | name "'" "Length" comparison length_operand
                   | boolean_factor [ ( "=" | "/=" ) boolean_factor ]
boolean_factor   ::= primary | "not" primary
primary          ::= validity_name
                   | visible_boolean_name | visible_boolean_literal
                   | visible_boolean_array_name "(" scalar_index_expression ")"
                   | boolean_function_call
                   | "(" condition ")"
comparison       ::= "=" | "/=" | "<" | "<=" | ">" | ">="
length_operand   ::= integer_literal | name "'" "Length"
```

`validity_name` follows the same context and hiding rules as the other calls.

String equality/inequality compares current bytes, case-sensitively. Unequal lengths
compare unequal. At least one operand must contain an initialized String name, slice or
Integer Image so Ada resolves the array type. Both operands must fit their incoming
path bounds before the comparison can establish any further facts.

Length predicates may read any earlier initialized String binding, including an alias or
mutable object; Character objects have no Length. Length remains fixed after initialization. The left operand must be a
binding's Length. Reversing a literal and Length is excluded to keep one canonical
comparison orientation in this initial predicate fragment. Arithmetic and attributes
other than Length are excluded from these length operands; the separate scalar
comparison grammar above admits Integer arithmetic. Ordering String bytes is excluded
because this fragment refines lengths, not lexical order. These are current scope
limits, not inherited Ada restrictions. The validity query is available in the
argument-input shell and the ordinary statement region of an admitted procedure;
it has no parentheses of its own. Visible predefined
`True` and `False` denote Boolean literals. Boolean equality and inequality
compare Boolean factors; ordering is excluded. The optional `not` belongs to its
factor, so `not Flag = True` compares `(not Flag)` with `True`, following Ada.
Comparing Boolean factors conservatively returns unchanged incoming facts on
both outcomes; facts established while evaluating a factor do not escape the
comparison.

`and then` evaluates its right operand only after a true left operand; `or else`
evaluates it only after a false left operand. That path's facts justify the right
operand. A chain uses exactly one of `and then`, `or else`, `and`, `or` or `xor`;
mixing them requires parentheses, following Ada's grammar. `not` takes one
primary, so a String, Character or Integer comparison requires `not (A = B)` and repeated
negation requires grouping. Eager `and`, `or` and `xor` evaluate both operands.
Each operand must be safe under the original incoming facts, independently of
the other operand's outcome; neither can guard the other. Both result outcomes
conservatively retain the original incoming scalar and String/input facts.
Neither operand of `xor` may contain another `xor`, including the implicit left
operand of a chain. Thus `A xor B` and independent `(A xor B) and (C xor D)`
are permitted, but `A xor B xor C` and `A xor (B xor C)` are excluded. Operator
spellings inside String or Character literals, comments or longer identifiers do not count.
This Silver resource restriction prevents repeated duplication by the pinned
proof producer's xor expansion; Ada itself allows the excluded forms. Multiple
parity steps can use ordinary Boolean assignments or initializers.
For example, `D /= 0 and (1 / D) = 1` cannot use the left test to justify its
division, whereas `D /= 0 and then (1 / D) = 1` can when the established interval
excludes zero. Parentheses and `not` retain existing short-circuit transfer rules.

A conditional executes the first true arm, its optional else, or no statements
if every condition is false and else is absent. Each written arm is nonempty and
may contain null, assignment, output, Reject in an argument shell or procedure,
and nested
conditionals and loops. Multiple conditionals and elsif arms are permitted up to the
complete-source bound, without a separate count or nesting cap.

True String equality (or false inequality) requires overlap of the operand
length intervals and refines the input-length interval accordingly. Equal
dynamic occurrence counts retain a path only when the non-input intervals
overlap; unequal counts derive lower and upper input-length bounds using
integer ceiling/floor division. For example, equality of `Input & Input`
with a two-to-three-byte Image leaves only input length 1. False String
equality does not imply unequal lengths. This does not narrow scalar intervals
or establish equal bytes for later mutable reads.
Length comparisons refine the valid-input interval and the invalid-input case.
An assignment preserves length facts because it preserves bounds, even when the
bytes change. A join keeps an interval covering both arms and retains guaranteed
invalid-input rejection only when every reachable invalid arm has rejected.
An omitted else joins the unchanged false path. Admission does not track general
mutable byte equalities across statements or disjoint sets of valid lengths;
these deliberate analysis limits keep composition and automatic discharge bounded.

### Integer literals in length predicates

An integer literal has value 0 through 4096. This scope limit keeps comparison
thresholds within the admitted String-length domain; larger thresholds and their
constant-result simplification are not part of the current analysis. Decimal
digits and leading zeroes
are admitted, with single underscores only between digits. Based literals use a
base from 2 through 16, decimal base spelling and appropriate case-insensitive
extended digits; both matching `#...#` and `:...:` delimiters are admitted under
Ada 2022 J.2(3). Examples include `4_096`, `016#0_FF#` and `2:11:`.

An optional `E` exponent contains decimal digits, may have a leading `+`, and
may use separators and leading zeroes. It multiplies by the numeral's base.
The exponent value is at most 4096, even for zero; this is an explicit frontend
resource limit, not Ada's universal-integer range. Parsing checks each operation
before overflow. There is no separate digit-count limit within the source bound.
Negative exponents (including `E-0`), fractions and mismatched delimiters are
excluded by integer-literal rules. Unary plus/minus are expressions rather than
literal spelling and remain outside this length-operand fragment, which does
not yet interpret general integer expressions. These exclusions do not claim
that Ada itself forbids signed expressions or larger integer values.

### Command-line initialization and path requirements

One declaration `D : constant String := initializer_name ([Default =>] L);`
follows the pragma before all other
declarations. It is the only initializer API call. Its immutable, one-based
String may be copied by later ordinary declarations. Initializers run before
body predicates, so later facts cannot justify earlier initialization.
Here `initializer_name` is `Silver_Arguments.First_Or_Default` or its unqualified
name under the context and hiding rules; square brackets describe the optional
named association and are not written Ada syntax.

The body may place predicates, assignments and returning Reject calls within
ordinary sequences and nested branches. Every possible invalid-input execution
must perform Reject and must make no output call. An explicit validity query is
one way to establish a safe path; a positive input length also excludes invalid
input because its initializer is empty. Output still needs the expression bound.
Reject sets failed status and returns: it does not terminate the path or provide
any validity/length fact. Later statements must remain safe and preserve the
invalid-input no-output requirement. A program may reject valid input by its own
logic, including an input-capacity rule.

The familiar outer guard is an instance of these rules:

```ada
if Silver_Arguments.Input_Is_Valid and then Name'Length <= 4088 then
   Silver_IO.Put_Line ("Hello, " & Name & "!");
else
   Silver_Arguments.Reject;
end if;
```

The guard may use a smaller capacity, other admitted literal spellings or an
alias's fixed Length. Repeated dynamic references require the corresponding
bound, such as `Name'Length <= 2048` before `Name & Name`. Safety facts apply
only where established; joining a small-length arm with an unrestricted arm
does not retain the small bound. Reject in an oversized arm also cannot justify
an unsafe expression after that join because Reject returns.

The [path-guard sample](samples/path_guards.adb) combines length alternatives,
short-circuiting, a branch-refined assignment, snapshots and rejection. The
[conditional-statement sample](samples/conditional_statements.adb) and older
fixed-guard samples remain instances of the same rules.

### Shared composition rules

Whitespace around punctuation is optional; adjacent word tokens require a separator,
and the final-bracket literal rule above also applies. Declarations precede the
entire executable body. Statements and recursive choices and loops compose under the
shared state, expression and effect rules; path facts and rejection requirements
apply at each executed operation and join. No application can call `Ada.Text_IO`,
libc imports or an unlisted library API.

The catalogue uses these construct identifiers:

| Capability | Admitted scope |
| --- | --- |
| `main_procedure`, `spark_mode_on`, `null_statement` | Fixed Main skeleton, required pragma, separate null shell and basic null statements. |
| `line_input_context`, `bounded_line_input` | Sole child context, sequential Main, positional reads on three distinct variables, literal replies and the [bounded control and guard subset](#bounded-local-line-input). |
| `runtime_context`, `argument_context` | Grouped, reordered or repeated with/use clauses for the selected runtime packages in each physical unit; with precedes use. |
| `string_literal`, `named_string_constant`, `named_string_variable` | Restricted literals and ordered initialized constant/mutable declarations. |
| `string_copy` | Snapshot initialization and current name reads for compatible assignments. |
| `string_expression`, `string_concatenation` | One through sixty-four leaves, including slice endpoint leaves; sixty-three operators shared with scalar arithmetic. |
| `character_literal`, `named_character_constant`, `named_character_variable`, `character_expression`, `character_comparison`, `character_assignment` | Printable Character values, initialized snapshots, assignment and all six comparisons with typed operands; no implicit String conversion or retained comparison facts. |
| `string_indexing`, `string_element_assignment`, `string_slice` | Fixed-bound String reads, element writes and bounded slices, with nonempty inferred index/endpoint intervals, actual lower bounds and explicit null-slice rules. |
| `scalar_integer_literal`, `named_integer_constant`, `named_integer_variable`, `integer_range_constraint`, `integer_expression`, `integer_assignment` | Scalar numerals, initialized Integer objects, optional static object constraints, checked interval arithmetic and range-preserving assignments. |
| `named_integer_subtype` | Direct Integer subtype declarations with nonempty static ranges, scalar object subtype marks and bounded fixed-array component marks. |
| `named_integer_array_type`, `integer_array_object`, `integer_array_read`, `integer_array_assignment` | Named constrained Integer-array types, explicitly initialized named/anonymous fixed-size objects, read-only formal component reads, checked subscripts and mutable Main component assignment. |
| `integer_array_bound_query`, `integer_array_range` | Static First/Last/Length on visible fixed Integer-array types, objects and formals, and Range counted loops; Boolean arrays and explicit dimensions excluded. |
| `boolean_array_object`, `boolean_array_read`, `boolean_array_assignment` | Explicitly initialized fixed-size Boolean arrays, typed indexed reads and mutable cell writes; stored flags retain no scalar or String/input facts. |
| `integer_array_iteration` | Forward/reverse iteration over constant Integer arrays, with immutable nonstatic elements, declared component entry bounds and existing guard/statement compositions. |
| `scalar_function`, `scalar_function_call` | Closed scalar-result functions with Integer/Boolean and read-only named Integer-array inputs, block or actual expression bodies, earlier-only typed calls throughout permitted expressions and snapshot initializers, full declared results and unchanged caller frames. |
| `bounded_library_packages` | One original package specification/body plus Main, initialized private scalar state, ordered scalar routines, qualified exports and complete unit/entity assurance. |
| `library_level_protected_objects` | One library-level protected object with initialized private Integer or Boolean components and nonblocking scalar operations. In the finite form, Main calls directly or through ordinary package procedures. |
| `static_protected_task_loops` | One or two single tasks declared in the package specification, each repeatedly calling one parameterless protected operation in a closed package form with null Main. |
| `protected_entry_barriers` | One procedure and one entry guarded by a private Boolean cell, each called by its own worker. |
| `scalar_worker_computation` | A feeder and a computing worker share one protected object. The worker receives one Integer, applies an ordinary function privately and publishes under a new acquisition. |
| `periodic_protected_worker` | One worker advances a guarded absolute deadline and delays before its protected procedure call. An optional untimed peer calls the entry. |
| `scalar_procedure`, `scalar_procedure_call` | Zero-/input-only or writable-mode procedures with closed local object frames, read-only named Integer-array inputs, leading scalar output initialization, earlier-only positional/named/mixed calls and nonaliasing range-checked copy-back. |
| `procedure_runtime_effects` | Existing output expressions, validity queries and returning rejection in ordinary local/package procedure statements, composed through calls with fresh invalid-output and guaranteed-rejection summaries. |
| `named_boolean_constant`, `named_boolean_variable`, `boolean_assignment`, `boolean_expression`, `boolean_comparison` | Initialized scalar Boolean objects, snapshot copies, assignment, logical expressions and Boolean equality/inequality under the visibility, evaluation and xor restrictions above; stored flags retain no scalar or String/input facts. |
| `integer_comparison`, `scalar_guard_refinement`, `integer_image`, `for_loop` | Bare mutable/immutable object, formal, index and element names against static thresholds, current read intervals with assignment replacement and branch hulls, standard decimal Image and scoped finite loops with captured bounds and mutable widening. |
| `expression_output`, `literal_output`, `named_output`, `concatenated_output` | Returning output calls with qualified or visible unqualified names and positional or `Item =>` actuals. |
| `argument_initialization`, `input_guard`, `capacity_guard`, `argument_rejection` | First/unique immutable input with positional or `Default =>` literal, path-derived validity/capacity and returning rejection; existing calls follow the shared visibility rules. |
| `string_equality`, `string_choice` | Nested predicates with nonempty statements, repeated `elsif`, optional `else` and path refinement. |
| `length_predicate`, `boolean_predicate`, `integer_literal` | Fixed-bound length comparisons, grouped short-circuit logic and bounded decimal/based integer spelling. |
| `string_assignment` | Fixed-bound assignment, including self-copy and path-established length equality. |
| `statement_sequence`, `basic_statement_sequence` | Nonempty finite ordered statements; basic sequences contain null, assignment, scalar procedure calls, output and argument-shell/procedure Reject; general sequences also contain choices and loops. |

Everything else is excluded, including derived scalar types, subtype alias chains, conversions,
other loop forms,
Boolean operations outside the specified fragment,
declaration regions beyond the scalar subprograms and bounded package units above, resizable strings, other array
operations, access types and file handles.
The catalogue's token arrays are informative skeletons, including qualified,
positional call examples; their construct conditions specify the context,
visibility and association alternatives. They are not a separate complete grammar.

## Meaning and assurance

`SPARK_Mode (On)` selects analysis without adding executable computation. Null
performs no action and returns normally. Runtime startup and external execution
conditions remain within the [trusted boundary](docs/trusted-boundary.md).

An output expression concatenates its operands' values in order; no separators
are inserted. Each name contributes its current bytes; declaration copies keep
their own snapshots when the original is later assigned. A dynamic-length binding contributes its current bytes, which assignments may
change while preserving its initially selected length. Each occurrence counts independently.
Literals preserve decoded bytes, including empty Strings and
escaped quotes. `Put_Line` requests the resulting bytes followed by exactly LF
(byte 10); `Put` requests just the resulting bytes. An empty `Put_Line` requests
one LF, while an empty `Put` writes no bytes. Both request a flush, including
empty `Put`; neither inserts separators between calls.

Command-line forms observe the arguments after the executable-name slot,
which normal supported startup supplies (`argc >= 1`):

| Input | Selected value and execution |
| --- | --- |
| No arguments | Select the decoded default. |
| Exactly one argument of 0 through 4096 printable ASCII bytes | Select those exact bytes, including an explicitly empty argument. |
| Extra arguments, an argument longer than 4096 bytes, or any byte outside 32 through 126 | Reject with status 1 and no application output. |

Valid input follows the written body predicates; a program may impose a smaller
capacity or reject for another specified condition. The initializer and validity
query observe the same immutable GNAT argument vector. Invalid input produces an
empty initializer, which may participate in safe assignments, but every admitted
invalid path must reject and cannot output. Retrieving an argument precedes its
length check; the input limit does not bound GNAT's allocation. Storage exhaustion
remains environmental. See the [argument boundary](docs/trusted-boundary.md#command-line-boundary).

The compiler convenience `silver run SOURCE -- [arguments...]` forwards the
suffix as the application's exact argument vector. It does not filter bytes or
relax the application input rules above. A bare `--`, or `silver run SOURCE`,
supplies no application arguments. Ordinary application exit statuses are
preserved; status 1 alone does not identify Reject, output failure or a failed
launch. The [CLI documentation](README.md#use-the-compiler) specifies diagnostics
and the external process/resource boundary.
Running a persistent application waits on its active partition. The sample
harness compiles it and then observes and stops the published executable
externally.

Successful output requires every byte write and the final `fflush(NULL)` to
succeed. Completion means host-stream acceptance, not reader consumption or
durable storage. A detected write/flush failure sets status 1 and returns from
`Put` or `Put_Line`; later statements and output calls still execute. A subsequent
success never clears a failed status. Accepted bytes concatenate in call order;
under failure the cumulative bytes need not be a prefix of the full intended
output. For `n` executed output calls the accepted trace has at most `n * 4097`
bytes; a `Put` contributes at most 4096 and a `Put_Line` at most 4097.
Reject sets status 1 and returns to the following statement. Partial output may
remain, including bytes flushed by runtime finalization. Signals such as SIGPIPE
may terminate the process before an imported call returns. External blocking,
storage exhaustion and process failure remain environmental; progress is an
explicit assumption. Standard output must be initialized and must not be
concurrently written or rebound. These
[external effect assumptions](docs/trusted-boundary.md#literal-output-boundary)
are unchanged.

Membership decides source shape, binding, operand counts, assignment
length equality and every initializer/body/intermediate value bound before invoking a prover. Initialization
establishes bytes and fixed bounds; assignments preserve each target's bounds
and other objects' snapshots. Argument normalization establishes a one-based
String of at most 4096 printable bytes. Path-sensitive predicates establish
validity and output-domain bounds for `D` and its dynamic aliases. The universal argument
must cover all admitted names, declarations, copies, argument vectors and paths.

Literal/static expressions and plain name output may have no Main safety checks.
Runtime concatenation and constrained scalar initialization/assignment can emit
range checks; copied dynamic-length assignments can emit length checks; scalar
arithmetic can emit overflow checks, division/remainder can emit nonzero-divisor
checks, and indexed array/String reads and writes can emit index checks. These
checks use `VC_RANGE_CHECK`, `VC_LENGTH_CHECK`, `VC_OVERFLOW_CHECK`,
`VC_DIVISION_CHECK` or `VC_INDEX_CHECK`. A finite protected application
requires exactly one Main-owned `VC_CEILING_PRIORITY_PROTOCOL` at the Main
declaration if a retained acquisition is reachable from Main, and none
otherwise. The witness names the selected package and object. All emitted
safety records require proved/info status, complete coverage, approved
dependencies and no suppression. The [report policy](docs/protected-objects-report-capacity.md)
relies on faithful generation of variable arithmetic checks by GNATprove.
Length checks require the fixed-bound argument; their absence through
static elimination is no longer a prerequisite for supporting copies.

Subprogram-bearing programs use GNATprove's `--no-inlining` analysis on the same
author source. Each declared subprogram, including an unused one, is checked
over its complete formal domain. Each application report must cover its source-declared entities exactly: Main and
its local functions/procedures, and, in a package application, the selected package
and all its declared routines. The package also owns the protected object
and each of its operations, including unused ones. The original package
specification and body are audited alongside Main. In a finite package,
only Main can own the ceiling check. In the [static task form](#static-tasks-and-persistent-protected-calls)
the package also owns each worker. Each task declaration requires exactly
one `VC_CEILING_PRIORITY_PROTOCOL` and one `VC_TASK_TERMINATION` proof of
nontermination. This holds even when two workers call the same action.
The null Main has no ceiling check. For an entry the package report owns
the entry action. Both ALI phases must identify the unique caller, the
entry, its queue and the matching direct and locking calls.
The scalar form adds a package function, two initialization witnesses at
the computing task's private declarations, one at the entry output and
one termination witness at the function declaration. The function
remains covered when the producer eliminates all its arithmetic checks.
The computing worker has three direct callees and one locking target.
[Scalar evidence](docs/scalar-workers.md#proof-and-reports) ties those
claims to the original sites and separates native checks from the
independent comparison of Why, SPARK and SARIF.
A periodic worker also owns five proved range checks at the selectors
of `Milliseconds` and `Seconds`, the two subtractions and the addition.
The [periodic report inventory](docs/periodic-workers.md#verification)
distinguishes the five external dependencies from application declarations
and accounts for the implicit clock read at the wait.
Successful `SUBPROGRAM_TERMINATION`
flow records establish the reported subprogram termination checks.
Local dependencies may name only the identified subprograms' effect and
absence-of-runtime-error claims; no authored function contract is introduced.
Each unit's runtime references are limited to its own resolved direct operations,
including checked unused procedures. Transitive procedure effects do not grant
a caller extra runtime imports. Runtime implementation evidence is audited
separately, including the required Put, Put_Line and First_Or_Default
postcondition witnesses. Authors supply no contracts.

Expression-function assurance must additionally cover the pinned producer's
actual logical definitions, defining equalities, original-source context and
every split primitive goal under the existing completion premise. Matching
report counts or successful samples do not establish that correspondence or a
universal solver/resource bound. Expression functions select no additional
safety-check class or authored contract. The Linux
delivery record covers these producer assumptions and the repaired source
correspondence for ordered procedure-output assignments.
[Delivery assurance](docs/scalar-expression-calls.md#delivery-assurance-and-validation)

In the local input form an overwritten read can produce an advisory for
each of the three actuals and for the reader's ghost observations `Stop`,
`Bytes` and `Used`. These are flow messages about unused results. They give
no credit for initializing an output, checking a slice or proving the reader.

All output policies classify finite lists of the exact `INEFFECTIVE` initializer
advisory. Assignment-bearing policies also classify the exact `unused assignment`
advisory. All output-capable policies also classify the exact `INEFFECTIVE` message
`statement has no effect` and `DEAD_CODE` message `this statement is never reached`,
produced by statically known predicates. Runtime-effect procedures additionally
permit the exact `INEFFECTIVE` message `subprogram "NAME" has no effect`, bound
to that declared procedure's exact name and declaration origin (`main.adb` or
the selected package specification snapshot). Repeated output permits the four exact overwritten
ghost targets `Written_Count`, `Flushed`, `Succeeded` and `Written_Bytes` with
an eligible direct `Put`/`Put_Line` operation or source-declared output-producing
procedure. The owning unit's imports select either those bare spellings or their
lowercase `silver_io.*` spellings. The procedure callee must have the exact
declaration spelling and fit the admitted call scope/order; functions and the
package root cannot own runtime output. These body flow advisories retain a location in
`main.adb`, the exact Main or declared local-subprogram entity, flow
provenance and no suppression. Package reports use the corresponding physical
snapshot filename, original source coordinates and source-owned package or
routine identities. Initializers still establish object bounds even when
their bytes are unused. Main and package-body warning lists additionally permit the exact producer
`imprecise-image` advisory, including its full message with exactly the producer's
`Image`, `image` or `IMAGE` spelling and its producer state; it never
discharges or removes a safety check. The [assurance policy](docs/assurance.md)
specifies its native/SARIF classification. It also permits the exact
`array-initialization` message `initialization of an array in FOR loop is handled
imprecisely [array-initialization]` with the same producer warning state. This
withholds a flow initialization fact and replaces no initialization or safety
obligation. Main and the selected package body also permit only the exact
`operator-reassociation` message `possible reassociation due to missing
parentheses [operator-reassociation]`. Its origin must be `main.adb` or the
selected package body snapshot's `.adb` filename, respectively.
It requires warning severity, trivial provenance, positive integer line and
column, unknown status, no entity or justification fields, an empty suppression
string and empty proof tree under the existing native field/projection policy
and the evidence auditor's exact producer-field and matching SARIF diagnostic
policy, detailed in the [trusted boundary](docs/trusted-boundary.md#audit-of-the-boundary).
It contributes no discharged check and permits no authored suppression. Package
reports exclude the array-initialization note. The Image note must originate in
the selected package body snapshot. Other warnings in the
audited reports fail; naming conventions that make GNATprove omit an advisory
do not change membership.

An identified local function or procedure may additionally carry the exact `UNUSED_VARIABLE`
message `unused variable "NAME"` for an unused formal. It retains warning severity,
flow provenance, a positive location in `main.adb`, the declared subprogram's entity
and no suppression or justification. `NAME` has Ada identifier spelling and is
bounded by the complete-source limit. This advisory does not discharge a safety
obligation and is not accepted for Main itself.

Two further flow advisories require the exact declared spelling of a formal of
their declared local-subprogram owner, never Main. `INOUT_ONLY_READ` accepts
only `"NAME" is not modified, could be IN` for a procedure's `in out` formal.
`UNUSED_INITIAL_VALUE` accepts only `unused initial value of "NAME"` for a
procedure's `in` or `in out` formal, or a function's `in` formal. Both require
warning severity, flow provenance, a positive location in `main.adb`, and no
suppression or justification field. Neither column equality nor record order
binds a formal. These advisories add no discharged check and waive none.

For the scalar-procedure increment, these application entities also
include declared local procedures. An unused scalar copy-back may produce the
exact `INEFFECTIVE` flow warning `"TARGET" is set by "PROCEDURE" but not used
after the call`, with a bare scalar target and a source-declared procedure name.
It retains the same warning provenance and contributes no discharged check.
The successful output-initialization records and all safety checks remain
independently required, as detailed in the [procedure capacity account](docs/scalar-procedures-report-capacity.md).

Faithful static evaluation, complete obligation/report generation, completeness
of the accepted producer shapes and pinned solver completion for the bounded
range/length/index/overflow/nonzero-divisor fragment remain explicit
[tool premises](docs/trusted-boundary.md#source-identity-and-program-proof-evidence).
Native examples corroborate them; they do not prove universal assurance.
Complete selected-library obligations remain mandatory for every output compile.
See [assurance.md](docs/assurance.md) and the
[For loops and integers delivery](docs/for-loops-integers.md) and
[bounded mutable Integer delivery](docs/bounded-mutable-integers.md) for exact
validation scope and subsequent review repairs.

Authors supply neither contracts nor proof annotations. Admission, proof and
compilation use the same source bytes. Main is snapshotted as `main.adb`.
Package applications copy their original specification and body under the
physical workspace stem defined in the bounded library package section.
All three snapshots are rechecked after proof and build. Every non-null
application selects six common library files including
the `Silver_IO` spec/body,
`Silver_Output_Libc` spec, `Silver_Arguments` spec/body and `Silver_Runtime` spec.
The compiler copies them unchanged, checks their identity after proof and build,
and audits all four library-unit reports. The local input form also selects
the `Silver_IO.Input` spec/body and `Silver_Input_Libc` spec under the same
checks. This brings its total to nine library files and six library reports
in addition to Main. Null selects no libraries. A proof or
build failure for admitted source is an implementation/toolchain defect; a
specified environmental execution failure is an outcome, not source rejection.

## Examples and growth

The [Include a file](samples/rosetta_include_a_file/main.adb) application
exercises a separate package specification/body and a scalar calculation. The
[two-cell FIFO queue](samples/rosetta_queue_definition/main.adb) provides scalar
push/pop/empty operations with explicit full and empty outcomes. The
[counter](samples/package_counter/main.adb) exercises private scalar state and
zero-formal operations. Their delivery checks are tracked in the
[package capability record](docs/bounded-library-packages.md).

The [sample manifest](samples/manifest.json) records each supported sample's
capabilities and either finite output and exit expectations or a bounded
persistent observation. The [static task counter](samples/static_task_counter/main.adb)
has two workers calling guarded counter updates. The
[mailbox](samples/static_task_mailbox/protected_example.adb) uses an
entry to wait for the producer's signal. The
[scalar worker](samples/scalar_worker/protected_example.adb) decodes
a player code and tries to claim a key under a fresh lock. The
[periodic worker](samples/periodic_worker/protected_example.adb) waits
for successive 100 ms targets before toggling its private flag. The
[checkpoint synchronization sample](samples/rosetta_checkpoint_synchronization/main.adb)
uses the same protected object to coordinate two workers' successive steps.
Existing null, literal, named, command-line,
greeting, assignment and branching samples remain instances of the complete shells
above. Tests admit, prove, build and execute the samples; examples exercise the rules
without replacing universal assurance. The [triangle](samples/for_loop_triangle.adb),
[specified-step values](samples/for_loop_step.adb) and [reverse
countdown](samples/for_loop_countdown.adb) exercise loop, immutable Integer
and standard Image forms. [Find square difference](samples/find_square_difference.adb)
uses a constrained mutable result and prints the first satisfying index, 501.
The [100 doors sample](samples/rosetta_100_doors.adb) uses a guarded visit
counter and prints every door's final state; its expected bytes come from an
independent pass-major toggle model. Its validation evidence is recorded in the
[guard delivery record](docs/scalar-guard-refinement.md#delivery-assurance-and-validation).

The [99 bottles sample](samples/rosetta_99_bottles_of_beer.adb) uses a reverse
counted loop and standard Integer Image to print all 99 verses through zero,
including Image's leading spaces. Its expected output covers every verse.

The [Rosetta sample delivery](docs/rosetta-supported-samples.md) exercises existing
output, names, copies, expressions and branches for the runnable tasks in #9.
It adds regression programs without extending the language.
The [five finite follow-on samples](docs/rosetta-finite-samples.md) exercise
static calculation, immutability, Integer numerals, conditional loop output and
a computed grid using the same admitted rules.

Language changes must specify exact syntax, restrictions, inherited semantics
and compositions. Before 1.0, intentional changes are reflected consistently in
the specification, catalogue, implementation, proofs and samples; Git records
the history. Every admitted program retains the Oracle's complete automatic
assurance. New support is complete only after all requirements of the
[development checkpoint](development.md#proof-loop-and-validation) are satisfied,
including its requirements for any reused regression results.
