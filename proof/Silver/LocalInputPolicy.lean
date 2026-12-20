module

public meta import Silver.ProtectedToolLiterals

@[expose] public section

namespace Silver.LocalInput.Policy

/-- These are the distinct obligations of the selected reader. The
unrecognized site in Ada is represented by none, outside the duty type. -/
inductive Duty
  | lineOutput | countOutput | statusOutput | stopOutput | bytesOutput
  | usedOutput | readResult | dependencies
  | postcondition | lineLower | lineUpper | observedByte | excessByte
  | usedInit | usedPreserved | lfInit | lfPreserved
  | invalidInit | invalidPreserved | bufferInit | bufferPreserved
  | lfIndex | invalidIndex | readPrecondition | bufferIndex
  deriving DecidableEq

def flow : List Duty :=
  [.lineOutput, .countOutput, .statusOutput, .stopOutput, .bytesOutput,
   .usedOutput, .readResult, .dependencies]

def proof : List Duty :=
  [.postcondition, .lineLower, .lineUpper, .observedByte, .excessByte,
   .usedInit, .usedPreserved, .lfInit, .lfPreserved, .invalidInit, .invalidPreserved,
   .bufferInit, .bufferPreserved, .lfIndex, .invalidIndex, .readPrecondition, .bufferIndex]

def duties := flow ++ proof

theorem duty_partition : duties.Nodup ∧ flow.length = 8 ∧ proof.length = 17 ∧
    duties.length = 25 := by decide

theorem all_duties (d : Duty) : d ∈ duties := by cases d <;> decide

inductive Rule
  | initialized | depends | post | range | init | preserve | pre | index
  deriving DecidableEq

inductive File | spec | body
  deriving DecidableEq

inductive Channel | flow | proof
  deriving DecidableEq

structure Site where
  line : Nat
  column : Nat
  deriving DecidableEq

/-- The rule disambiguates the two loop invariant obligations at each
of the four shared locations. Site selection uses only the preserve bit.
The aggregate pass checks the full rule separately. -/
def Duty.site : Duty → Site
  | .lineOutput => ⟨23, 25⟩
  | .countOutput => ⟨23, 49⟩
  | .statusOutput => ⟨23, 52⟩
  | .stopOutput => ⟨25, 33⟩
  | .bytesOutput => ⟨25, 39⟩
  | .usedOutput => ⟨25, 46⟩
  | .readResult => ⟨11, 7⟩
  | .dependencies => ⟨24, 11⟩
  | .postcondition => ⟨28, 13⟩
  | .lineLower => ⟨34, 24⟩
  | .lineUpper => ⟨34, 40⟩
  | .observedByte => ⟨35, 56⟩
  | .excessByte => ⟨48, 47⟩
  | .usedInit | .usedPreserved => ⟨27, 43⟩
  | .lfInit | .lfPreserved => ⟨29, 12⟩
  | .invalidInit | .invalidPreserved => ⟨31, 12⟩
  | .bufferInit | .bufferPreserved => ⟨34, 12⟩
  | .lfIndex => ⟨29, 46⟩
  | .invalidIndex => ⟨32, 36⟩
  | .readPrecondition => ⟨36, 34⟩
  | .bufferIndex => ⟨67, 19⟩

def Duty.rule : Duty → Rule
  | .lineOutput | .countOutput | .statusOutput | .stopOutput | .bytesOutput
  | .usedOutput | .readResult => .initialized
  | .dependencies => .depends
  | .postcondition => .post
  | .lineLower | .lineUpper => .range
  | .usedInit | .lfInit | .invalidInit | .bufferInit => .init
  | .usedPreserved | .lfPreserved | .invalidPreserved | .bufferPreserved => .preserve
  | .readPrecondition => .pre
  | .observedByte | .excessByte | .lfIndex | .invalidIndex | .bufferIndex => .index

def Duty.message : Duty → List Char
  | .lineOutput => driver_chars% r#"initialization of \"Line\" proved"#
  | .countOutput => driver_chars% r#"initialization of \"N\" proved"#
  | .statusOutput => driver_chars% r#"initialization of \"Status\" proved"#
  | .stopOutput => driver_chars% r#"initialization of \"Stop\" proved"#
  | .bytesOutput => driver_chars% r#"initialization of \"Bytes\" proved"#
  | .usedOutput => driver_chars% r#"initialization of \"Used\" proved"#
  | .readResult => driver_chars% r#"initialization of \"Got\" proved"#
  | .dependencies => driver_chars% "data dependencies proved"
  | .postcondition => driver_chars% "postcondition proved"
  | .lineLower | .lineUpper => driver_chars% "range check proved"
  | .usedInit | .lfInit | .invalidInit | .bufferInit => driver_chars% "loop invariant initialization proved"
  | .usedPreserved | .lfPreserved | .invalidPreserved | .bufferPreserved =>
    driver_chars% "loop invariant preservation proved"
  | .readPrecondition => driver_chars% "precondition proved"
  | .observedByte | .excessByte | .lfIndex | .invalidIndex | .bufferIndex => driver_chars% "index check proved"

def Duty.file : Duty → File
  | .lineOutput | .countOutput | .statusOutput | .stopOutput | .bytesOutput | .usedOutput
  | .dependencies | .postcondition | .lineLower | .lineUpper | .observedByte | .excessByte => .spec
  | _ => .body

def Duty.channel (d : Duty) : Channel := if d ∈ flow then .flow else .proof

def Duty.selects (d : Duty) (s : Site) (preserve : Bool) : Bool :=
  decide (s = d.site) && match d.rule with
    | .preserve => preserve
    | .init => !preserve
    | _ => true

def select (s : Site) (preserve : Bool) : Option Duty :=
  duties.find? fun d => d.selects s preserve

set_option maxHeartbeats 2000000 in
theorem site_roundtrip (d : Duty) : select d.site (decide (d.rule = .preserve)) = some d := by
  cases d <;> decide

theorem distinct_sites {a b : Duty} (same : a.site = b.site) (rule : a.rule = b.rule) :
    a = b := by
  have h := site_roundtrip a
  rw [same, rule, site_roundtrip] at h
  exact Option.some.inj h.symm

inductive Entity
  | main | inputPackage | readLine | putLine | readByte | setExitStatus | inputLibc | other
  deriving DecidableEq

/-- The byte decoder has checked the exact rule spelling, source names,
diagnostic shape and provenance. Unrecognized fields fail there. Keep
the two physical coordinates, status, owner and suppressions explicit. -/
structure Result where
  site : Site
  file : File
  rule : Rule
  message : List Char
  owner : Entity
  channel : Channel
  checkFile : File
  checkSite : Site
  info : Bool
  statusUnknown : Bool
  unmodified : Bool

def Result.witness (r : Result) := select r.site (decide (r.rule = .preserve))

def RowValid (kind : Channel) (r : Result) (d : Duty) : Prop :=
  kind = d.channel ∧ r.channel = kind ∧
  (kind = .proof → r.checkFile = d.file ∧ r.checkSite = r.site) ∧
  r.owner = .readLine ∧ r.file = d.file ∧ r.rule = d.rule ∧ r.message = d.message ∧
  r.info = true ∧ r.statusUnknown = true ∧ r.unmodified = true

def accepts (kind : Channel) (r : Result) : Prop :=
  ∃ d, r.witness = some d ∧ RowValid kind r d

theorem accepted_iff (kind : Channel) (r : Result) :
    accepts kind r ↔ ∃ d, r.site = d.site ∧ RowValid kind r d := by
  constructor
  · rintro ⟨d, h, valid⟩
    have found := List.find?_some h
    exact ⟨d, of_decide_eq_true (Bool.and_eq_true_iff.mp found).1, valid⟩
  · rintro ⟨d, same, valid⟩
    have rule : r.rule = d.rule := valid.2.2.2.2.2.1
    exact ⟨d, by unfold Result.witness; rw [same, rule, site_roundtrip], valid⟩

def Channel.required : Channel → List Duty
  | .flow => Silver.LocalInput.Policy.flow
  | .proof => Silver.LocalInput.Policy.proof

theorem channel_iff (d : Duty) (k : Channel) : d ∈ k.required ↔ k = d.channel := by
  cases k <;> cases d <;> decide

/-- Each list is scanned once for all row checks and once per exact
witness. Counting by equality of witnesses makes row order irrelevant. -/
structure Audit (k : Channel) (rows : List Result) : Prop where
  every : ∀ r ∈ rows, accepts k r
  exact : ∀ d ∈ k.required, (rows.map Result.witness).count (some d) = 1

theorem all_required {rows : Channel → List Result} (ok : ∀ k, Audit k (rows k)) (d : Duty) :
    ((rows d.channel).map Result.witness).count (some d) = 1 :=
  (ok d.channel).exact d ((channel_iff d d.channel).mpr rfl)

theorem no_foreign_row {k rows} (ok : Audit k rows) {r : Result} (mem : r ∈ rows) :
    ∃ d ∈ k.required, r.witness = some d ∧ RowValid k r d := by
  obtain ⟨d, h, valid⟩ := ok.every r mem
  exact ⟨d, (channel_iff d k).mpr valid.1, h, valid⟩

end Silver.LocalInput.Policy
