module

public import Silver.PeriodicReader
public import Silver.ApplicationPackageUnitEntryDomains
public import Silver.ProtectedActionEntrySources

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.BodyContext
open Compose Compose.Expressions PackageBindings ApplicationPackageNames ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageObjectRows

/-- Override only the context callback. The normal package reader and
protected readers use the original text, offsets, and package bindings.
Outside Task_Context's Cursor precondition the total model returns zero. -/
def context (text : Source) (start : Nat) : Names.Context :=
  {after := if 1 ≤ start ∧ start ≤ text.length + 1 then Reader.taskContext text start else 0}

def calls (base : UnitCalls) : UnitCalls := {base with readContext := context}

theorem context_bounds {text start} (present : (context text start).after ≠ 0) :
    start ≤ (context text start).after ∧ (context text start).after ≤ text.length + 1 := by
  dsimp only [context] at present ⊢
  split
  · dsimp only [Reader.taskContext]
    split <;> omega
  · simp_all

/-- Successful original header readers retain a positive incoming cursor
and advance within the same source. This is independent of body semantics. -/
private structure CursorStep (text : Source) (start stop : Nat) : Prop where
  incoming : stop ≠ 0 → start ≠ 0
  advances : stop ≠ 0 → start ≤ text.length + 1 → start < stop ∧ stop ≤ text.length + 1

private theorem CursorStep.follow {text start middle stop}
    (first : CursorStep text start middle) (next : CursorStep text middle stop) :
    CursorStep text start stop := by
  refine ⟨fun present => first.incoming (next.incoming present), ?_⟩
  intro present bounded
  have before := first.advances (next.incoming present) bounded
  have after := next.advances present before.2
  exact ⟨Nat.lt_trans before.1 after.1, after.2⟩

private theorem fixed_step (text : Source) (position : Nat) (spelling : String) (word : Bool)
    (nonempty : 0 < spelling.toList.length) : CursorStep text position (fixedAfter text position spelling word) :=
  ⟨fixedAfter_nonzero, fun present _ => fixed_window nonempty present⟩

private theorem name_step (text : Source) (position : Nat) :
    CursorStep text position (nameAfter text (skipAt text position)) := by
  constructor
  · intro present zero
    have live := (model_name_advances text _ present).1
    simp [zero, skipAt] at live
  · intro present bounded
    have named := model_name_advances text _ present
    exact ⟨Nat.lt_of_le_of_lt (skipAt_advances text position bounded (Nat.ne_of_gt named.1)) named.2,
      model_name_valid text _⟩

private theorem word_step (text : Source) (position : Nat) (word : String) :
    CursorStep text position (packageWord text position word) := by
  dsimp only [packageWord]
  split
  · exact name_step text position
  · exact ⟨fun absent => False.elim (absent rfl), fun absent => False.elim (absent rfl)⟩

private theorem pragma_step (text : Source) (position : Nat) :
    CursorStep text position (sparkPragmaAfter text position) :=
  (((((fixed_step text position "pragma" true (by decide)).follow
    (fixed_step text _ "spark_mode" true (by decide))).follow
    (fixed_step text _ "(" false (by decide))).follow
    (fixed_step text _ "on" true (by decide))).follow
    (fixed_step text _ ")" false (by decide))).follow
    (fixed_step text _ ";" false (by decide))

private def bodyCursor (text : Source) (start : Nat) : Nat :=
  sparkPragmaAfter text (tokenAfter text (nameAfter text (skipAt text
    (packageWord text (packageWord text start
      "package") "body"))) (.word "is"))

private theorem body_cursor_step (text : Source) (start : Nat) :
    CursorStep text start (bodyCursor text start) :=
  ((((word_step text _ "package").follow (word_step text _ "body")).follow
    (name_step text _)).follow (fixed_step text _ "is" true (by decide))).follow (pragma_step text _)

def withContext (read : Source → Nat → Names.Context) (base : UnitCalls) : UnitCalls :=
  {base with readContext := read}

def Advances (read : Source → Nat → Names.Context) : Prop :=
  ∀ text start, (read text start).after ≠ 0 →
    start ≤ (read text start).after ∧ (read text start).after ≤ text.length + 1

/-- The scalar body does not consume a timing clause. The zero sentinel
is unreachable at a valid application body start. -/
def plain (text : Source) (start : Nat) : Names.Context :=
  {after := if start ≤ text.length + 1 then start else 0}

theorem plain_bounds : Advances plain := by
  intro text start
  simp only [plain]
  split <;> omega

private theorem unit_start_position {calls : UnitCalls} {text : Source} {exports : ParserState}
    {info : Metadata} {state : UnitState}
    (entered : startUnit calls text exports info = .continued state) :
    state.globals.position = calls.sparkPragmaAfter text (calls.takeToken text
      (calls.nameAfter text (calls.skipAt text (calls.packageWord text
        (calls.packageWord text (calls.readContext text (info.units .packageBody).first).after
          "package") "body"))) (.word "is")) ∧ state.globals.position ≠ 0 := by
  dsimp only [startUnit] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · rename_i present
      cases entered
      exact ⟨rfl, present⟩

/-- Both the plain and periodic routes install the physical body start,
while the protected declaration always follows the entire header. -/
theorem positionsWith {read : Source → Nat → Names.Context} (bounds : Advances read) {reader : BooleanElaboration.Native.Reader}
    {completion : Source → ParserState → Metadata → CompletionResult}
    {text : Source} {exports : ParserState} {info : Metadata} {state : UnitState}
    (entered : startUnit (withContext read (unitReaders reader completion)) text exports info = .continued state) :
    (info.units .packageBody).first < state.globals.position ∧ state.globals.position ≤ text.length + 1 := by
  have position : state.globals.position = bodyCursor text (read text (info.units .packageBody).first).after ∧ state.globals.position ≠ 0 := by
    simpa only [withContext, unitReaders, bodyCursor] using unit_start_position entered
  have live : bodyCursor text (read text (info.units .packageBody).first).after ≠ 0 := position.1 ▸ position.2
  have path := body_cursor_step text (read text (info.units .packageBody).first).after
  have contextLive := path.incoming live
  have contextBefore := bounds _ _ contextLive
  have moved := path.advances live contextBefore.2
  rw [position.1]
  exact ⟨Nat.lt_of_le_of_lt contextBefore.1 moved.1, moved.2⟩

theorem positions {reader : BooleanElaboration.Native.Reader}
    {completion : Source → ParserState → Metadata → CompletionResult}
    {text : Source} {exports : ParserState} {info : Metadata} {state : UnitState}
    (entered : startUnit (calls (unitReaders reader completion)) text exports info = .continued state) :
    (info.units .packageBody).first < state.globals.position ∧ state.globals.position ≤ text.length + 1 := by
  exact positionsWith (read := context) (fun _ _ => context_bounds) entered

set_option backward.dsimp.instances true
attribute [local irreducible] context packageWord sparkPragmaAfter tokenAfter PackageBindings.sameName

/-- Use the original context cursor in the installed reader frame. No
assumption about an already accepted task or successful footer is used. -/
theorem domainWith {read : Source → Nat → Names.Context} (bounds : Advances read) (reader : BooleanElaboration.Native.Reader)
    (completion : Source → ParserState → Metadata → CompletionResult)
    {text : Source} (valid : ValidText text) (exports : ParserState) (framed : ReaderFrame text exports)
    (info : Metadata) (typed : info.Typed) {state : UnitState}
    (entered : startUnit (withContext read (unitReaders reader completion)) text exports info = .continued state) :
    UnitDomain text state := by
  have cursor := positionsWith bounds entered
  have bounded := Nat.le_trans (Nat.le_of_lt cursor.1) cursor.2
  have positive := (typed.2.2.1 .packageBody).1
  dsimp +instances only [startUnit, withContext, unitReaders] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · cases entered
      refine ⟨⟨⟨positive, framed.typed.capacity, framed.typed.namesCount, framed.typed.names,
        framed.typed.scalarCount, framed.typed.scalars, framed.typed.subtypeCount, framed.typed.subtypes,
        framed.typed.booleanCount, framed.typed.firstParameter, framed.typed.firstProcedureParameter⟩, ?_⟩,
        typed.1, ?_, typed.2.2⟩
      · have original := framed.valid
        simp only [ApplicationPackageFrames.stateValid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at original ⊢
        exact ⟨cursor.2, bounded, original.2.2⟩
      · have word (position : Nat) (word : String) : ValidCursor text (packageWord text position word) := by
          change packageWord text position word ≤ text.length + 1
          unfold ApplicationPackageNames.packageWord
          dsimp +instances only
          split
          · exact model_name_valid text _
          · exact Nat.zero_le _
        let clauses := read text (info.units .packageBody).first
        let bodyEnd := packageWord text (packageWord text clauses.after "package") "body"
        have first := model_skip_valid text bodyEnd (word _ "body")
        have last := model_name_valid text (skipAt text bodyEnd)
        unfold NameSpan.Typed
        change _ ≤ maxSourceLength + 1 ∧ _ ≤ maxSourceLength + 1
        exact ⟨Nat.le_trans first (Nat.add_le_add_right valid.2 1),
          Nat.le_trans last (Nat.add_le_add_right valid.2 1)⟩

theorem domain (reader : BooleanElaboration.Native.Reader)
    (completion : Source → ParserState → Metadata → CompletionResult)
    {text : Source} (valid : ValidText text) (exports : ParserState) (framed : ReaderFrame text exports)
    (info : Metadata) (typed : info.Typed) {state : UnitState}
    (entered : startUnit (calls (unitReaders reader completion)) text exports info = .continued state) :
    UnitDomain text state := by
  exact domainWith (read := context) (fun _ _ => context_bounds) reader completion valid exports
    framed info typed entered

end Silver.Packages.ProtectedObjects.StaticTasks.BodyContext
