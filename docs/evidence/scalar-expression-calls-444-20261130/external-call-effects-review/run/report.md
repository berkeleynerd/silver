# Review: typed read effects, object identity and writable alias checks (#462 / #444)

**This is a static review of three uncompiled drafts against baseline `67a4db6f18`.** I ran nothing; no draft was compiled, proved or tested, so nothing here validates an implementation.

## Verdict

The representation is sufficient: a private-state bitset plus one watched `(defining span, kind)` identity can express every existing scalar alias check. The `Private_State_Of` / `Callee_Reads` repair is sound, and I found no defect in the code the packet shows.

The packet omits joins its own interfaces depend on. Two of them admit SPARK-illegal programs if left out, so they block enabling calls. One contract is incomplete.

| ID | Severity | Finding |
|---|---|---|
| A1 | must repair before enabling calls | Nothing in the packet produces `Condition.Reads`; without a Boolean object-read join, Boolean state reads drop out of routine summaries |
| A2 | must repair before enabling calls | Writable-versus-writable distinctness disappears with the lexical replay; it needs an explicit identity comparison |
| A3 | required proof obligation already planned | `Private_State_Of` proves "no false ID" only; "no missed ID" needs a catalogue invariant the sketch does not state |
| A4 | required proof obligation already planned | Watch non-interference and state/watch coherence, needed for the per-target replay |
| A5 | required proof obligation already planned | Boolean-array, String, Character and Image joins (Main only) |
| A6 | optional | Three simplifications and one language decision to record |

A3 and A4 are new statements of the planned identity/alias obligation, not separately tracked items.

**What is assurance-critical.** As I read SPARK RM 6.4.2 (not confirmed by a producer run), only two alias checks are needed for GNATprove to accept a call:
- two writable actuals must not name one object;
- a writable actual that is private state must not be a global of the callee, which requires complete `May_Read`/`May_Write` summaries.

The sibling-read rule and the "`May_Write` versus input reads" rule are Silver's own conservative rules for by-copy scalars. A lost read is assurance-critical only when it reaches a routine summary. Elsewhere it makes the compiler accept a program `language.md:809-813` excludes, which still proves.

## Q1. Sufficiency, by path

| Path | Result |
|---|---|
| Local procedure call | Watch is the binding span from `Scalar_Target`/`Boolean_Target`; `Object_Read` sets the bit at the atom. Local functions add nothing because their frames are closed. Sufficient. |
| Package-internal | A state row carries `States (s).Name`, so `Private_State_Of` returns `s`; an explicit read sets both bit `s` and the watched bit. Sufficient. |
| Qualified Main | The watch is a Main span and never a state. `Callee_Reads` adds `May_Read`; the watched bit stays false. Sufficient. |
| Nested call | `Policy.Watch` threads through every level; effects union. Sufficient. |
| Subscript | `Subscript.Reads` (`prepare-effects.py:43`); the array object itself is effect-free. Sufficient. |
| Bare zero-formal | `Read_User_Call` zero branch into `Call_Value` and `Callee_Reads` (`typed-input.ada:240-242`). Sufficient. |
| Formal labels | `Input_Association` selects by spelling and never hands a label to the expression reader. Correct. |
| Boolean | Join missing from the packet (A1). |
| Image, String, Character | Join missing from the packet (A5). |

The per-target replay happens only at the outer procedure statement, because functions have no writable actuals. It multiplies work by the number of non-state writable targets and does not compound with nesting; the baseline already replays (`src/silver_output_profile.adb:6934-6936`).

### A1. No producer for `Condition.Reads`

- **Anchors.** `typed-input.ada:45-46` consumes `Condition.Reads`. `prepare-effects.py:43,46` patches only the Integer atom and subscript. Baseline `Boolean_Atom_After` (`:4475-4498`) returns a cursor only; `Condition_Result` (`:4165-4168`) has no effect field.
- **Failing route if omitted.** This is rejected today: the prefix scan at `:10179` records `Ready` and `:9743-9746` rejects the call. With typed effects and no Boolean join, `Get.May_Read` is empty and `Get (Ready)` is admitted, though `Ready` is both the `out` actual and a global input of `Get`.

```ada
package P is
   pragma SPARK_Mode (On);
   procedure Get (Flag : out Boolean);
   procedure Run;
end P;
package body P is
   pragma SPARK_Mode (On);
   Ready : Boolean := False;
   procedure Get (Flag : out Boolean) is
   begin
      Flag := not Ready;
   end Get;
   procedure Run is
   begin
      Get (Ready);
   end Run;
end P;
```

- **Smallest repair.**
  - The unqualified hit at `:4495` returns `Object_Read (…, Boolean_Kind, False)` on the binding's span; qualified hits and literals return `No_Reads`.
  - `Condition_Result` gains `Reads`; `Invalid_Condition` and `Invalidate_Condition` (`:4169`, `:4213`) set `No_Reads`.
  - `Same_Condition` (`:4255`) compares `Reads`. The comment at `:4224` says each `Logical_Equal` body is proved, so an omission should fail there.
  - Negation, grouping, relations, Boolean equality and both chain forms union their operands.
- **Focused check.** The program above and three variants must be rejected: a guard read, a `False and then Ready` arm, an empty loop. `Get (Other)` stays accepted. Run `dev.py prove --subprogram` on the changed atom, primary and `Same_Condition`.

### A2. Writable-versus-writable distinctness

- **Anchors.** `Procedure_Payloads_Free` scans every association, writable siblings included (`:6886-6893`); `Package_Call_At` loops over all `J /= I` (`:9747-9751`). `Procedure_Target_Actual` (`:6676-6699`) reads a bare name and yields no effect.
- **Failing route if omitted.** `Both (X, X)` with two `in out` formals has no input payload, so every `Watched_Object` is false and the call is admitted.
- **Smallest repair.** Compare `(Definition, Kind)` for every pair of writable targets. Equivalently, give each writable payload the effect `Object_Read (target)` in the alias pass.
- **Focused check.** `Both (X, X)`, `Both (A => X, B => X)` and the same state twice in a package routine are rejected; `Both (X, Y)` is accepted.

## Q2. Do spans identify the same object?

Yes, under the invariants below. Spans identify declarations, not activations. That is enough: there is no recursion and a callee's frame is never merged into a caller's.

| Case | What the frame holds | Outcome |
|---|---|---|
| Package state | `States (s).Name` itself (`:9160-9163`, `:9176-9178`), copied by `Routine_Frame` (`:10074-10075`) | Identity holds |
| Spec/body formals | Frames bind `Body_Name` (`:10105`, `:10195`); labels compare `Spec_Name` (`typed-catalog.ada:154`) | Never compared as identities |
| Copied or compacted frames | `Hide_Outer` moves rows and keeps spans (`:9053`, `:9067`) | Spans survive; indexes do not |
| Same-spelled local or formal | Different span; the exact-span test rejects it | Does not acquire the state ID |
| Loop binder over a state | Binder row wins lookup | Reads resolve to the binder |
| Imported constants | Spec spans with a qualifier; `Object_Read` returns no effect | Never a watch, never state |
| Main-local formals | Signature spans in a frame built from `Initial_State` (`:8408-8416`) | Unique and closed |

**Smallest required invariants.**
1. **State names are valid and pairwise distinct by spelling.** True by construction (`:9124`, and `:9130` via `Package_Name_Fresh` `:8820-8831`). It is absent from `Packages.Valid_Metadata` (`src/silver_package_bindings.adb:35-48`) and from `Valid_Function_Catalog` (`typed-catalog.ada:17-20`). Lean has it as `StateDeclarations.names`/`.spelling` (`proof/Silver/ApplicationPackageVisibleStateLayout.lean:49-54`).
2. **A visible row carries a state's span exactly when it is that state's row.** Lean: `stateIndex` (`ApplicationPackageFrameLayout.lean:25-27`) and `GlobalRowsClear` (`ApplicationPackageGlobalShadowHistory.lean:19-23`).
3. **`Catalog.Library_Info.States` is the table the frame was built from**, with `State_Count = 0` for `Closed_Local` and single-unit catalogues.
4. **Spans are injective within a frame** (`RowsValid.unique`, `ApplicationPackageFrameLayout.lean:69-72`). This is needed only for conservativity; soundness does not need it.

**A3, the incomplete precondition.** `Private_State_Of`'s postcondition says a non-zero result matches. `Lookup_State` scans downward by spelling (`adb:120-134`), so a later same-spelled state would return 0 for a real state and silently skip the state-target check. Invariant 1 rules this out, but the sketch does not state it. Close it with one Lean lemma: under `StateDeclarations`, `Private_State_Of` equals `stateIndex`.

**Role, mask and precedence order.** Correct as drafted:
- `No_User_Calls` exits first.
- `Head_Hidden` checks both masks, every binding kind, subtypes and the full formal slice before any callable lookup.
- Unqualified names resolve to local functions in Main and closed locals, and to earlier completions in package routines.
- Qualified names resolve only in Main, against the imported package.

## Q3. Joins in the call/input interfaces

| Property | Where preserved | Remaining join |
|---|---|---|
| Array-read mode | `Policy.Array_Reads` into the Integer input (`typed-input.ada:52`) and the condition reader (`:45`) | Call dispatch inside the reader must pass its inherited policy, never `Ordinary_Input` (`:6-7`). The Boolean-array primary (`:4441-4465` baseline) has no mode today and must apply it (`language.md:699-702`). |
| Formal-name mask | `Catalog.Formals` in `Head_Hidden` (`typed-catalog.ada:45`), fixed per body | None |
| Named permutation | `Seen` plus exact arity (`typed-input.ada:94`, `:164-192`); `Union_Reads` is order-independent | None |
| Operand budget | Each Integer input has its own count, dropped at `:55-56`; the call is one operand (`:201`) | None |
| Common flow | One `Facts` for every step; Boolean outcome flows dropped at `:46` | The Boolean call primary must return both flows unchanged |
| Identity table | `:49-53` passes both `Context.Scalar_Names` and `Exec_Context => Context` | Require the two tables to be the same whenever calls are enabled |

## Q4. Contracts and lemmas

**Minimum native contracts.**
1. `Reads` is part of every functional model the Static postconditions compare.
2. Failure is canonical: `After = 0` implies `Reads = No_Reads`.
3. `Within (Reads.State_Reads, Catalog.Library_Info.State_Count)` on every reader, as `Object_Read` already states.
4. Watch non-interference (A4): changing `Watch` changes only `Watched_Object`. This makes the replay's same-cursor requirement provable.
5. State/watch coherence (A4): if `Private_State_Of (Watch) = s /= 0`, then `Watched_Object = State_Reads (s)`. It follows from the three drafted postconditions and is preserved by union. The earlier false-bit draft would have violated it.
6. Role closure: `Closed_Local` and `No_User_Calls` reads have empty `State_Reads`. This justifies the local branch of `Call_Value` (`typed-input.ada:202-204`).
7. Outer procedure, both walkers:
   - A2's identity check;
   - one replay per non-state target;
   - `May_Write` disjoint from every actual's `State_Reads`;
   - a state target outside the callee's `May_Read` and `May_Write`;
   - a statement summary containing all actual reads and the callee's `May_Read`.

**Minimum Lean lemmas.**
1. `Private_State_Of` equals `stateIndex` under `StateDeclarations` (A3).
2. Visible winner: a row read at an occurrence is the lookup winner of its own span. Extend `scalar_source_original_lookup` (`ApplicationPackageScalarReadIdentity.lean:46-66`) to call-bearing syntax and Boolean atoms.
3. Effect soundness by induction over the typed reading: every global cell in the tree's semantic read set has its bit set. The read set extends `integerReads`/`conditionReads` (`PackageReindex.lean:71-77`, `:130-136`) with callee effects at call leaves, assuming `EffectSummaries.Included` for earlier routines. The converse gives exactness.
4. The watched bit equals `valueMentions` (`ScalarProcedureSyntax.lean:47-99`), extended at call leaves by "an actual mentions the cell, or the cell is global and in the callee's reads". Soundness uses lemmas 1 and 3; the converse uses `RowsValid.unique`.
5. Scalar cells lie outside every array's cells, so `No_Reads` for bare arrays and `Subscript.Reads` for components match `valueMentions`.
6. Watch non-interference, and order independence of the input fold.
7. Call-free agreement: on call-free trees the new inference equals the old, and typed reads are contained in the lexical `stateReads`/`actualNameFree` result. No admitted program is lost.

**Already sound as drafted.**
- The representation and the repair.
- Structural effects over both short-circuit arms.
- Failed and speculative paths: effects are returned values of `Global => null` functions and every failing return is `Invalid`, so nothing leaks.
- Shape-only attributes, literals and nominal bare-array actuals as `No_Reads`.
- Labels, precedence and the input interfaces.

**Needs implementation.**
- A1 and A2.
- A5: the String-layer result records need a `Reads` field. Otherwise `Bump (X, Integer'Image (X) = "1")` is admitted in Main against `language.md:809-813`.
- The statement-level unions the prior review already requires (N3, not repeated).

**Design defects.** None found in the shown code.

**A6, optional.**
- Replace the spelled lookup in `Private_State_Of` with an exact-span scan; it equals `stateIndex` with no premise.
- `prepare-effects.py:36-39` adds the `Reads` equation only on the success side of the four builder postconditions; add the failure side.
- Record an `in out` state target's own incoming read in the actual's `State_Reads`, as `:9722-9724` does lexically.
- Decision to record: the "`May_Write` versus input reads" rule now bites in Main, for example `P.Update (Arg => P.Read_S)` when `Update` writes the state `Read_S` reads. That follows `language.md:953-961` as written and is not SPARK-required as I read the RM. The representation supports keeping or relaxing it.

## Not established

- The flat reader, the condition reader and both outer-procedure walkers are not in the packet. I inferred the extended `Read_Integer_Expression` signature, `Read_Condition_Into (…, Catalog, Policy)` and `Matching_Close` from call sites.
- My SPARK RM 6.4.2 classification is from the rule text as I recall it. Two producer probes would settle it: the A1 program should draw an aliasing error, and `Write (Target => State, Arg => Earlier_Read)` should not.
- That `Logical_Equal` bodies are checked rests on the source comment at `:4224`.
