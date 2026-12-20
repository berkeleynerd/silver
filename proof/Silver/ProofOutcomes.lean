module

public import Silver.ProofOutcomesSource
public meta import Silver.ProtectedToolLiterals
public meta import Silver.CertificateWitness

@[expose] public section
namespace Silver.ProofOutcomes

/-! The pure decisions in Silver_Proof_Outcomes operate on observations.
The producer, JSON traversal and process status are outside these decisions.
None of the fields below is a successful-report audit. -/

inductive Vote | valid | timeout | stepLimit | memoryLimit | other
inductive Finding | missing | timeout | stepLimit | memoryLimit | unproved | provedGoal

abbrev Attempts := Vote → Bool

structure Summary where
  readable : Bool
  complete : Bool
  malformed : Bool
  foreignRow : Bool
  conflict : Bool
  counterexampleSearch : Bool
  found : Finding → Bool

def Vote.name : Vote → List Char
  | .valid => driver_chars% "Valid"
  | .timeout => driver_chars% "Timeout"
  | .stepLimit => driver_chars% "Step_Limit"
  | .memoryLimit => driver_chars% "Memory_Limit"
  | .other => driver_chars% "Other"

def Finding.name : Finding → List Char
  | .missing => driver_chars% "Missing"
  | .timeout => Vote.timeout.name
  | .stepLimit => Vote.stepLimit.name
  | .memoryLimit => Vote.memoryLimit.name
  | .unproved => driver_chars% "Unproved"
  | .provedGoal => driver_chars% "Proved_Goal"

/-- Both record expressions use a pointwise disjunction with the
corresponding field of the accumulator. -/
def accumulate (left right : α → Bool) : α → Bool := fun field => left field || right field

def renderField (name left right : List Char) :=
  name ++ driver_chars% " => " ++ left ++ ['.'] ++ name ++ driver_chars% " or else" ++ right

def combine (left right : Attempts) : Attempts := accumulate left right

def Vote.render (v : Vote) :=
  renderField v.name (driver_chars% "Left") (driver_chars% " Right." ++ v.name)

inductive Test | present (v : Vote) | absent (v : Vote)

def Test.eval (a : Attempts) : Test → Bool
  | .present v => a v
  | .absent v => !(a v)

def Test.render : Test → List Char
  | .present v => driver_chars% "Goal." ++ v.name
  | .absent v => driver_chars% "not Goal." ++ v.name

def Finding.tests : Finding → List Test
  | .missing =>
    [.absent .valid, .absent .timeout, .absent .stepLimit, .absent .memoryLimit, .absent .other]
  | .timeout => [.absent .valid, .present .timeout]
  | .stepLimit => [.absent .valid, .present .stepLimit]
  | .memoryLimit => [.absent .valid, .present .memoryLimit]
  | .unproved => [.absent .valid, .present .other]
  | .provedGoal => [.present .valid]

def includeGoal (prior : Summary) (goal : Attempts) : Summary :=
  {prior with found := accumulate prior.found fun f => f.tests.all (Test.eval goal)}

def Finding.render (f : Finding) :=
  let indent := match f with
    | .missing => driver_chars% "\n          "
    | _ => [' ']
  let row := fun (tests : List Test) =>
    List.intercalate (driver_chars% " and then ") (tests.map Test.render)
  let rhs := match f.tests with
    | [test] => test.render
    | [a, b, c, d, e] =>
      ['('] ++ row [a, b, c] ++ driver_chars% "\n           and then " ++ row [d, e] ++ [')']
    | tests => ['('] ++ row tests ++ [')']
  renderField f.name (driver_chars% "Prior") (indent ++ rhs)

def source : List Char :=
  driver_chars% r###"with Ada.Text_IO;
with Silver_Platform;

--  Observations only. No result of this package is evidence sufficient
--  to authorize a build. The original reports remain in the workspace.
package Silver_Proof_Outcomes with SPARK_Mode => On is
   type Summary is record
      Readable, Complete, Malformed, Missing : Boolean := False;
      Foreign_Row, Conflict, Counterexample_Search : Boolean := False;
      Timeout, Step_Limit, Memory_Limit, Unproved, Proved_Goal : Boolean := False;
   end record;

   --  Alternatives compete within one goal. Distinct goals accumulate
   --  independently. A counterexample search is never a proof attempt.
   type Attempts is record
      Valid, Timeout, Step_Limit, Memory_Limit, Other : Boolean := False;
   end record;

   function Combine (Left, Right : Attempts) return Attempts is
     ("### ++ List.intercalate (driver_chars% ",\n      ")
    ([Vote.valid, .timeout, .stepLimit, .memoryLimit, .other].map Vote.render) ++ driver_chars% r###")
     with Global => null;

   function Include_Goal (Prior : Summary; Goal : Attempts) return Summary is
     (Prior with delta
        "### ++ List.intercalate (driver_chars% ",\n        ")
    ([Finding.missing, .timeout, .stepLimit, .memoryLimit, .unproved, .provedGoal].map Finding.render) ++
  driver_chars% r###")
     with Global => null;

   procedure Inspect (Name, Body_Name, Spec_Name : String; Result : out Summary)
     with Global => (In_Out => Ada.Text_IO.File_System),
       Pre => Silver_Platform.Valid_Path (Name),
       Post => (if Result.Complete then Result.Readable);
end Silver_Proof_Outcomes;
"###

set_option maxRecDepth 5000 in
theorem source_exact : Source.proofOutcomes = String.ofList source := by
  kernel_exact (Eq.refl Source.proofOutcomes)

/-- Alternatives are merged only within the current goal. -/
theorem alternatives (prior : Attempts) (xs : List Attempts) (v : Vote) :
    (xs.foldl combine prior) v = true ↔ prior v = true ∨ ∃ a ∈ xs, a v = true := by
  induction xs generalizing prior with
  | nil => simp
  | cons a xs ih => simp [ih, combine, accumulate, or_assoc]

def votes (xs : List Attempts) : Attempts := xs.foldl combine (fun _ => false)

def Seen (xs : List Attempts) (v : Vote) : Prop := ∃ a ∈ xs, a v = true

theorem votes_iff (xs : List Attempts) (v : Vote) : votes xs v = true ↔ Seen xs v := by
  simp [votes, alternatives, Seen]

/-- The specification quantifies over individual alternatives. A valid
result defeats all losing attempts for this goal alone. -/
def Finding.applies (xs : List Attempts) : Finding → Prop
  | .missing =>
    ¬Seen xs .valid ∧ ¬Seen xs .timeout ∧ ¬Seen xs .stepLimit ∧ ¬Seen xs .memoryLimit ∧ ¬Seen xs .other
  | .timeout => ¬Seen xs .valid ∧ Seen xs .timeout
  | .stepLimit => ¬Seen xs .valid ∧ Seen xs .stepLimit
  | .memoryLimit => ¬Seen xs .valid ∧ Seen xs .memoryLimit
  | .unproved => ¬Seen xs .valid ∧ Seen xs .other
  | .provedGoal => Seen xs .valid

theorem tests_iff (xs : List Attempts) (f : Finding) :
    f.tests.all (Test.eval (votes xs)) = true ↔ f.applies xs := by
  cases f <;> simp [Finding.tests, Test.eval, Finding.applies, Bool.eq_false_iff, votes_iff]

def observe (prior : Summary) (xs : List Attempts) := includeGoal prior (votes xs)

/-- No later goal can erase a prior finding, including a missing sibling
or a non-resource failure accompanying a resource limit. -/
theorem goals (prior : Summary) (groups : List (List Attempts)) (f : Finding) :
    (groups.foldl observe prior).found f = true ↔
      prior.found f = true ∨ ∃ xs ∈ groups, f.applies xs := by
  induction groups generalizing prior with
  | nil => simp
  | cons xs groups ih =>
    simp only [List.foldl_cons, ih, observe, includeGoal, accumulate, Bool.or_eq_true, tests_iff]
    simp [or_assoc]

theorem unchanged (prior : Summary) (groups : List (List Attempts)) :
    let result := groups.foldl observe prior
    result.readable = prior.readable ∧ result.complete = prior.complete ∧
      result.malformed = prior.malformed ∧ result.foreignRow = prior.foreignRow ∧
      result.conflict = prior.conflict ∧ result.counterexampleSearch = prior.counterexampleSearch := by
  induction groups generalizing prior with
  | nil => simp
  | cons xs groups ih => exact ih (observe prior xs)

end Silver.ProofOutcomes
