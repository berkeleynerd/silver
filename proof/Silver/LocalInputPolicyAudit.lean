module

public import Silver.LocalInputPolicyDispatch

@[expose] public section
namespace Silver.LocalInput.Policy

def expectedResult (d : Duty) : Result :=
  ⟨d.site, d.file, d.rule, d.message, .readLine, d.channel, d.file, d.site, true, true, true⟩

theorem emits (d : Duty) : (expectedResult d).witness = some d :=
  site_roundtrip d

theorem accepts_expected (d : Duty) : accepts d.channel (expectedResult d) :=
  ⟨d, emits d, rfl, rfl, fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
theorem obligations_suffice (k : Channel) : Audit k (k.required.map expectedResult) := by
  constructor
  · intro r present
    obtain ⟨d, mem, rfl⟩ := List.mem_map.mp present
    rw [(channel_iff d k).mp mem]
    exact accepts_expected d
  · intro d mem
    have eq : Result.witness ∘ expectedResult = some := funext emits
    rw [List.map_map, eq]
    rw [(channel_iff d k).mp mem]
    cases d <;> decide

/-- A Main can lose both calls, or retain either one independently.
All premises for a claim come from one retained view of the report. -/
def targets (v : View) : List Entity :=
  (if v.read then [.readLine] else []) ++ (if v.reply then [.putLine] else [])

def premises (v : View) (c : Claim) : List Claim :=
  (targets v).flatMap fun e =>
    if c.token = .effects then [⟨e, .effects⟩]
    else [⟨e, .effects⟩, ⟨e, .safety⟩, ⟨e, .post⟩]

theorem targets_iff (v : View) (e : Entity) :
    e ∈ targets v ↔ (e = .readLine ∧ v.read = true) ∨ (e = .putLine ∧ v.reply = true) := by
  cases v <;> cases e <;> decide

theorem premises_iff (v : View) (c r : Claim) :
    r ∈ premises v c ↔ r.owner ∈ targets v ∧ (r.token = .effects ∨ c.token ≠ .effects) := by
  obtain ⟨owner, ct⟩ := c
  obtain ⟨target, rt⟩ := r
  cases ct <;> cases rt <;> simp [premises]

theorem premises_suffice (v : View) (c : Claim) (valid : (Job.main v).allowed c = true) :
    EntryOK (.main v) ⟨c, premises v c⟩ := by
  have owner : c.owner = .main := (of_decide_eq_true valid).1
  refine ⟨valid, ?_, ?_⟩
  · obtain ⟨e, t⟩ := c
    change e = .main at owner
    subst e
    cases v <;> cases t <;> decide
  · intro r
    simp [premises_iff, targets_iff, Job.requiredReference, owner]

def mainEntries (v : View) (n : Needs) : List Entry :=
  (if n.safety then [⟨Slot.mainSafety.claim, premises v Slot.mainSafety.claim⟩] else []) ++
  (if n.effects then [⟨Slot.mainEffects.claim, premises v Slot.mainEffects.claim⟩] else [])

theorem main_suffices (v : View) (n : Needs) (live : (Job.main v).live n) :
    Dependencies (.main v) n (mainEntries v n) := by
  refine ⟨?_, ?_, ?_, live⟩
  · intro e mem
    have a := premises_suffice v Slot.mainSafety.claim rfl
    have b := premises_suffice v Slot.mainEffects.claim rfl
    obtain ⟨s, t⟩ := n
    cases s <;> cases t <;> simp [mainEntries] at mem <;> grind
  · obtain ⟨s, t⟩ := n
    cases s <;> cases t <;> rfl
  · intro slot
    obtain ⟨s, t⟩ := n
    cases s <;> cases t <;> cases slot <;> simp [mainEntries, Entry.slot, slot_index, Job.requiredSlot]


def readerCalls : List Claim :=
  [⟨.readByte, .effects⟩, ⟨.readByte, .safety⟩, ⟨.setExitStatus, .effects⟩, ⟨.setExitStatus, .safety⟩]

def readerEntries : List Entry :=
  [⟨Slot.elaboration.claim, []⟩, ⟨Slot.readerSafety.claim, readerCalls⟩,
   ⟨Slot.readerPost.claim, readerCalls⟩]

theorem reader_suffices (n : Needs) : Dependencies .reader n readerEntries := by
  refine ⟨?_, by decide, ?_, trivial⟩
  · intro e member
    simp only [readerEntries, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;>
      refine ⟨rfl, by decide, ?_⟩ <;>
      rintro ⟨owner, token⟩ <;> cases owner <;> cases token <;> decide
  · intro slot
    cases slot <;> simp [readerEntries, Entry.slot, slot_index, Job.requiredSlot]

theorem libc_suffices (n : Needs) : Dependencies .libc n [] := by
  refine ⟨by simp, rfl, ?_, trivial⟩
  intro s
  simp [Job.requiredSlot]

def expectedMaps : Job → Maps
  | .reader => ⟨[.inputPackage, .readLine, .readByte, .setExitStatus],
                 [(.inputPackage, .all), (.readLine, .all)]⟩
  | .libc => ⟨[.inputLibc, .readByte], [(.inputLibc, .all), (.readByte, .spec)]⟩
  | .main v => ⟨.main :: targets v, [(.main, .all)]⟩

theorem maps_suffice (j : Job) (sourceReply : Bool)
    (permitted : ∀ v, j = .main v → v.reply = true → sourceReply = true) :
    MapsOK j sourceReply (expectedMaps j) := by
  refine ⟨?_, ?_, ?_, ?_, permitted⟩
  · cases j with
    | main v => cases v <;> decide
    | _ => decide
  · cases j <;> simp [expectedMaps]
  · intro e
    cases j with
    | main v => cases v <;> cases e <;> decide
    | _ => cases e <;> decide
  · intro e c
    cases j <;> cases e <;> cases c <;> simp [expectedMaps, Job.coverage]


/-- Normalized evidence for the three input-specific report jobs.
The arrays below are in a canonical order. Acceptance of producer order
uses membership, uniqueness and witness counts instead of list equality. -/
structure Report (replies : Bool) (v : View) (n : Needs) : Prop where
  mainMaps : MapsOK (.main v) replies (expectedMaps (.main v))
  mainDependencies : Dependencies (.main v) n (mainEntries v n)
  readerMaps : MapsOK .reader false (expectedMaps .reader)
  readerDependencies : Dependencies .reader (needs false false) readerEntries
  obligations : ∀ k : Channel, Audit k (k.required.map expectedResult)
  libcMaps : MapsOK .libc false (expectedMaps .libc)
  libcDependencies : Dependencies .libc (needs true true) []

theorem report (replies : Bool) (v : View) (n : Needs)
    (allowed : v.reply = true → replies = true) (live : (Job.main v).live n) :
    Report replies v n where
  mainMaps := maps_suffice _ _ (by intro w eq; cases eq; exact allowed)
  mainDependencies := main_suffices _ _ live
  readerMaps := maps_suffice _ _ (by intro w eq; contradiction)
  readerDependencies := reader_suffices _
  obligations := obligations_suffice
  libcMaps := maps_suffice _ _ (by intro w eq; contradiction)
  libcDependencies := libc_suffices _

/-- Exhibit compatible normalized evidence for either source form.
This does not predict which calls a particular producer retained. The
report theorem above covers every permitted retained view. -/
theorem exists_report (replies flowEmpty proofEmpty : Bool) :
    ∃ v, Report replies v (needs flowEmpty proofEmpty) := by
  let n := needs flowEmpty proofEmpty
  let v : View := if n.safety || n.effects then
                    (if replies then .both else .readOnly) else .eliminated
  refine ⟨v, report replies v n ?_ ?_⟩
  · unfold v n
    cases replies <;> cases flowEmpty <;> cases proofEmpty <;> decide
  · unfold v n
    cases replies <;> cases flowEmpty <;> cases proofEmpty <;>
      simp [needs, Job.live]

end Silver.LocalInput.Policy
