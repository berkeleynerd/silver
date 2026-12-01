module

public import Silver.ScalarCallMixedGroupMarks
public import Silver.ComposeBooleanDeclarationSource

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.GroupScan.Native
open SourceBridge

inductive Arm | stringLiteral | character | opening | closing | arrow | comparison | range | word
  deriving DecidableEq

def Arm.guard : Arm → String
  | .stringLiteral => "Text (First) = Character'Val (34)"
  | .character => "Text (First) = Character'Val (39)"
  | .opening => "Text (First) = Character'Val (40)"
  | .closing => "Text (First) = ')'"
  | .arrow => "Text (First) = '=' and then First < Text'Last and then Text (First + 1) = '>'"
  | .comparison => "Mark = Boolean_Operator and then State.Nested = 0 and then Text (First) in '=' | '<' | '>'"
  | .range => "Mark = Index_Range and then State.Nested = 0 and then First < Text'Last and then Text (First) = '.' and then Text (First + 1) = '.'"
  | .word => "Is_Letter (Text (First))"

def Arm.commands : Arm → List String
  | .stringLiteral => expectedTokens "Next.Position := Literal_At (Text, First).After; if Next.Position = 0 then return No_Group_Mark; end if;"
  | .character => expectedTokens "After := Character_Literal_After (Text, First); if After /= 0 then Next.Position := After; end if;"
  | .opening => expectedTokens "if State.At_Start then Next.Leading_Groups := State.Leading_Groups + 1; Next.At_Start := True; else Next.Nested := State.Nested + 1; end if;"
  | .closing => expectedTokens "if State.Nested > 0 then Next.Nested := State.Nested - 1; elsif State.Leading_Groups > 0 then Next.Leading_Groups := State.Leading_Groups - 1; elsif Mark = Matching_Close then return Has_Group_Mark; else return No_Group_Mark; end if;"
  | .arrow => expectedTokens "Next.Position := First + 2;"
  | .comparison | .range => expectedTokens "return Has_Group_Mark;"
  | .word =>
    expectedTokens "After := Name_After (Text, First); if After /= 0 then if Mark = Boolean_Operator and then State.Nested = 0 and then" ++
    expectedTokens "(Name_Is (Text, First, After, \"and\") or else Name_Is (Text, First, After, \"or\") or else Name_Is (Text, First, After, \"xor\") or else Name_Is (Text, First, After, \"not\"))" ++
    expectedTokens "then return Has_Group_Mark; end if; Next.Position := After; end if;"

def arms : List Arm := [.stringLiteral, .character, .opening, .closing, .arrow, .comparison, .range, .word]

def Arm.matches (text : Source) (first : Nat) (state : CursorState) (mark : Mark) : Arm → Bool
  | .stringLiteral => decide (Cursor.byteAt text first = 34)
  | .character => decide (Cursor.byteAt text first = 39)
  | .opening => decide (Cursor.byteAt text first = 40)
  | .closing => decide (Cursor.byteAt text first = 41)
  | .arrow => decide (Cursor.byteAt text first = 61 ∧ first < text.length ∧ Cursor.byteAt text (first + 1) = 62)
  | .comparison => decide (mark = .booleanOperator ∧ state.nested = 0 ∧
      (Cursor.byteAt text first = 61 ∨ Cursor.byteAt text first = 60 ∨ Cursor.byteAt text first = 62))
  | .range => decide (mark = .indexRange ∧ state.nested = 0 ∧ first < text.length ∧
      Cursor.byteAt text first = 46 ∧ Cursor.byteAt text (first + 1) = 46)
  | .word => Named.letter (Cursor.byteAt text first)

def moved (state : CursorState) (position : Nat) : CursorState := {state with position, atStart := false}

def Arm.eval (text : Source) (first : Nat) (state : CursorState) (mark : Mark) : Arm → Step
  | .stringLiteral =>
    let after := (Compose.literalAt text first).after
    if after = 0 then .finished false else .next (moved state after)
  | .character =>
    let after := Compose.characterLiteralAfter text first
    .next (moved state (if after = 0 then first + 1 else after))
  | .opening =>
    let next := moved state (first + 1)
    if state.atStart then .next {next with leading := state.leading + 1, atStart := true}
    else .next {next with nested := state.nested + 1}
  | .closing =>
    let next := moved state (first + 1)
    if state.nested > 0 then .next {next with nested := state.nested - 1}
    else if state.leading > 0 then .next {next with leading := state.leading - 1}
    else .finished (decide (mark = .matchingClose))
  | .arrow => .next (moved state (first + 2))
  | .comparison | .range => .finished true
  | .word =>
    let after := Compose.nameAfter text first
    if after = 0 then .next (moved state (first + 1))
    else if mark = .booleanOperator ∧ state.nested = 0 ∧ logicalWord text first after then .finished true
    else .next (moved state after)

def select (text : Source) (first : Nat) (state : CursorState) (mark : Mark) : List Arm → Step
  | [] => .next (moved state (first + 1))
  | arm :: rest => if arm.matches text first state mark then arm.eval text first state mark else select text first state mark rest

def step (text : Source) (state : CursorState) (mark : Mark) : Step :=
  let first := Compose.skipAt text state.position
  if first = 0 ∨ first > text.length then .finished false else select text first state mark arms

/-- The source guard for a Boolean or range mark includes its current depth.
The token reader classifies the same byte first and checks the depth in
`advance`. A suppressed mark advances one byte through both implementations. -/
theorem step_projection (text : Source) (state : CursorState) (mark : Mark) :
    step text state mark =
      match nextToken text state.position with
      | none => .finished false
      | some (after, token) => advance state mark after token := by
  unfold step nextToken
  dsimp only
  generalize Compose.skipAt text state.position = first
  by_cases ended : first = 0 ∨ first > text.length
  · simp [ended]
  simp only [ite_eq_right ended, arms, select, Arm.matches, decide_eq_true_eq]
  by_cases isString : (Cursor.byteAt text first) = 34
  · simp only [isString, ite_true, Arm.eval]
    split <;> rfl
  by_cases isChar : (Cursor.byteAt text first) = 39
  · simp [isChar, Arm.eval, advance, moved]
  by_cases isOpen : (Cursor.byteAt text first) = 40
  · simp [isOpen, Arm.eval, advance, moved]
  by_cases isClose : (Cursor.byteAt text first) = 41
  · simp [isClose, Arm.eval, advance, moved]
  simp only [ite_eq_right isString, ite_eq_right isChar, ite_eq_right isOpen, ite_eq_right isClose]
  by_cases arrow : (Cursor.byteAt text first) = 61 ∧ first < text.length ∧ Cursor.byteAt text (first + 1) = 62
  · simp [arrow, Arm.eval, advance, moved]
  simp only [ite_eq_right arrow]
  by_cases comparison : (Cursor.byteAt text first) = 61 ∨ (Cursor.byteAt text first) = 60 ∨ (Cursor.byteAt text first) = 62
  · rcases comparison with eq | eq | eq
    all_goals by_cases found : mark = .booleanOperator ∧ state.nested = 0
    all_goals simp [eq, Arm.eval, advance, moved, found, Named.letter]
  simp only [ite_eq_right comparison]
  by_cases range : (Cursor.byteAt text first) = 46 ∧ first < text.length ∧ Cursor.byteAt text (first + 1) = 46
  · obtain ⟨eq, inside, following⟩ := range
    by_cases found : mark = .indexRange ∧ state.nested = 0
    all_goals simp [eq, Arm.eval, advance, moved, found, inside, following, Named.letter] <;> grind
  have noCompar : ¬(mark = .booleanOperator ∧ state.nested = 0 ∧ ((Cursor.byteAt text first) = 61 ∨ (Cursor.byteAt text first) = 60 ∨ (Cursor.byteAt text first) = 62)) :=
    fun hit => comparison hit.2.2
  have noRange : ¬(mark = .indexRange ∧ state.nested = 0 ∧ first < text.length ∧
      (Cursor.byteAt text first) = 46 ∧ Cursor.byteAt text (first + 1) = 46) := fun hit => range ⟨hit.2.2.2.1, hit.2.2.1, hit.2.2.2.2⟩
  simp only [ite_eq_right noCompar, ite_eq_right noRange, ite_eq_right range]
  by_cases letter : Named.letter (Cursor.byteAt text first) = true
  · simp only [letter, ite_true, Arm.eval]
    split
    · rfl
    · by_cases word : logicalWord text first (Compose.nameAfter text first) = true
      all_goals simp [word, advance, moved]
  · simp [letter, advance, moved]

/-- The same call to Group_Mark_Step drives the executable loop and its
ghost recurrence. The induction measure is the remaining original bytes. -/
def loop (text : Source) (mark : Mark) (state : CursorState) (bound : state.position ≤ text.length + 1) : Bool :=
  match taken : step text state mark with
  | .finished yes => yes
  | .next next => loop text mark next (by
      rw [step_projection] at taken
      split at taken
      · contradiction
      · rename_i after token emitted
        rw [advance_position taken]
        exact (nextToken_extent bound emitted).2)
termination_by text.length + 1 - state.position
decreasing_by
  rw [step_projection] at taken
  split at taken
  · contradiction
  · exact step_decreases bound (by assumption) taken

private theorem loop_of_reading {text mark state result} (source : Reading text mark state result)
    (bound : state.position ≤ text.length + 1) : loop text mark state bound = result := by
  induction source with
  | @endOfSource st emitted =>
    have done : step text st mark = .finished false := by rw [step_projection, emitted]
    rw [loop]
    split <;> grind
  | @matched st after token found emitted taken =>
    have done : step text st mark = .finished found := by rw [step_projection, emitted]; exact taken
    rw [loop]
    split <;> grind
  | @skipped st after token successor found emitted taken _ ih =>
    have more : step text st mark = .next successor := by rw [step_projection, emitted]; exact taken
    rw [loop]
    split
    · grind
    · rename_i next nextEq
      have same := Step.next.inj (nextEq.symm.trans more)
      subst next
      exact ih _

theorem loop_eq (text : Source) (mark : Mark) (state : CursorState) (bound : state.position ≤ text.length + 1) :
    loop text mark state bound = run text mark state bound :=
  loop_of_reading (run_reading bound _ rfl) bound

def Arm.render (arm : Arm) : List String := expectedTokens arm.guard ++ ["then"] ++ arm.commands

def stepTokens : List String :=
  expectedTokens "First : constant Literal_Position := Skip_At (Text, State.Position); Next : Group_Cursor := State; After : Literal_Position; begin" ++
    expectedTokens "if First = 0 or else First > Text'Last then return No_Group_Mark; end if; Next.Position := First + 1; Next.At_Start := False; if" ++
    ["elsif"].intercalate (arms.map Arm.render) ++ expectedTokens "end if; return Next; end Group_Mark_Step;"

def loopTokens : List String :=
  expectedTokens "State : Group_Cursor := (Start, 0, 0, Mark = Boolean_Operator, False);" ++
  expectedTokens "Expected : constant Boolean := Group_Mark_Model (Text, State, Mark) with Ghost => Static; begin loop" ++
  expectedTokens "pragma Loop_Invariant (Valid_Group_Cursor (Text, State)); pragma Loop_Invariant (Static => Expected = Group_Mark_Model (Text, State, Mark));" ++
  expectedTokens "pragma Loop_Variant (Increases => State.Position); declare Next : constant Group_Cursor := Group_Mark_Step (Text, State, Mark);" ++
  expectedTokens "Tail : constant Boolean := Group_Mark_Model (Text, State, Mark) with Ghost => Static; begin" ++
  expectedTokens "pragma Assert (Static => Expected = Tail and then Tail = (if Next.Position = 0 then Next.Found else Group_Mark_Model (Text, Next, Mark)));" ++
  expectedTokens "if Next.Position = 0 then return Next.Found; end if; State := Next; end; end loop; end Group_Contains;"

structure Checked (tokens : List String) : Prop where
  stepHeader : functionHeader "group_mark_step" "is" tokens =
    some (expectedTokens "(Text : String; State : Group_Cursor; Mark : Group_Mark) return Group_Cursor")
  stepBody : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "group_mark_step" tokens = some stepTokens
  loopHeader : functionHeader "group_contains" "is" tokens =
    some (expectedTokens "(Text : String; Start : Literal_Position; Mark : Group_Mark) return Boolean")
  loopBody : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "group_contains" tokens = some loopTokens

end Silver.ScalarFunctions.Occurrence.Mixed.GroupScan.Native
