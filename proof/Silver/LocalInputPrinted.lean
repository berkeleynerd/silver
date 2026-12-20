module

public import Silver.LocalInputPolicyAudit
public import Silver.LocalInputToolsAssurance

@[expose] public section

namespace Silver.LocalInput.Policy

/-- Producer order is unconstrained, including the order of references
within each claim. Multiplicities are retained. -/
structure PrintedMaps (actual expected : Maps) : Prop where
  names : actual.names.Perm expected.names
  coverage : actual.coverage.Perm expected.coverage

theorem PrintedMaps.ok {actual expected j reply} (printed : PrintedMaps actual expected)
    (spec : MapsOK j reply expected) : MapsOK j reply actual :=
  ⟨printed.names.nodup_iff.mpr spec.unique,
    (printed.coverage.map Prod.fst).nodup_iff.mpr spec.single,
    fun e => printed.names.mem_iff.trans (spec.entities e),
    fun e c => printed.coverage.mem_iff.trans (spec.covered e c), spec.permitted⟩

structure PrintedEntries (actual expected : List Entry) : Prop where
  claims : (actual.map Entry.claim).Perm (expected.map Entry.claim)
  edges : ∀ e ∈ actual, ∃ f ∈ expected, e.claim = f.claim ∧ e.references.Perm f.references

theorem PrintedEntries.ok {j n actual expected} (printed : PrintedEntries actual expected)
    (spec : Dependencies j n expected) : Dependencies j n actual := by
  have slots : (actual.map Entry.slot).Perm (expected.map Entry.slot) := by
    have h := printed.claims.map Claim.index
    rw [List.map_map, List.map_map] at h
    exact h
  refine ⟨?_, (fresh_iff _ _).mpr ⟨slots.nodup_iff.mpr ((fresh_iff _ _).mp spec.unique).1,
    by simp⟩, fun s => slots.mem_iff.trans (spec.complete s), spec.live⟩
  intro e mem
  obtain ⟨f, present, same, refs⟩ := printed.edges e mem
  have good := spec.every f present
  refine ⟨same.symm ▸ good.allowed, (fresh_iff _ _).mpr
    ⟨refs.nodup_iff.mpr ((fresh_iff _ _).mp good.freshReferences).1, by simp⟩, ?_⟩
  intro r
  rw [same, refs.mem_iff, good.complete]

theorem printed_duties {k : Channel} {actual} (printed : List.Perm actual (k.required.map expectedResult))
    (spec : Audit k (k.required.map expectedResult)) : Audit k actual :=
  ⟨fun r mem => spec.every r (printed.mem_iff.mp mem),
    fun d mem => ((printed.map Result.witness).count_eq (some d)).trans (spec.exact d mem)⟩

def Site.positive (s : Site) : Prop := 0 < s.line ∧ 0 < s.column

/-- Common JSON decoding checks the producer, severity, proof credit and
absence of suppressions. These are the additional Application_Check_Site
operands of the input branch, including both unmodified coordinates. -/
structure MainRow where
  owner : Entity
  file : String
  checkFile : String
  site : Site
  checkSite : Site
  rule : String
  message : String
  status : String

def MainRow.valid (r : MainRow) : Prop :=
  r.owner = .main ∧ r.file = "main.adb" ∧ r.checkFile = "main.adb" ∧
    r.rule = "VC_RANGE_CHECK" ∧ r.message = "range check proved" ∧ r.status = "unknown" ∧
    r.site.positive ∧ r.site = r.checkSite

def rangeRow (s : Site) : MainRow :=
  ⟨.main, "main.adb", "main.adb", s, s, "VC_RANGE_CHECK", "range check proved", "unknown"⟩

/-- The common flow decoder supplies owner, location, warning class and
advisory spelling. These are the retained unproved-status observations,
one per diagnostic, even for repeated reads and unreachable statements. -/
structure MainReport where
  maps : Maps
  dependencies : List Entry
  flow : List String
  proof : List MainRow

def MainReport.required (r : MainReport) := needs r.flow.isEmpty r.proof.isEmpty

structure MainReport.Accepted (r : MainReport) (reply : Bool) (v : View) : Prop where
  maps : MapsOK (.main v) reply r.maps
  dependencies : Dependencies (.main v) r.required r.dependencies
  flow : ∀ status ∈ r.flow, status = "unknown"
  proof : ∀ row ∈ r.proof, row.valid

structure ReaderReport where
  maps : Maps
  dependencies : List Entry
  rows : Channel → List Result
  imported : Maps
  importedClaims : List Entry
  importedRows : Channel → List Result

structure ReaderReport.Accepted (r : ReaderReport) : Prop where
  maps : MapsOK .reader false r.maps
  dependencies : Dependencies .reader (needs false false) r.dependencies
  rows : ∀ k, Audit k (r.rows k)
  imported : MapsOK .libc false r.imported
  importedClaims : Dependencies .libc (needs true true) r.importedClaims
  empty : ∀ k, r.importedRows k = []

/-- An order retains the exact normalized generated obligation and the
source schema index as well as the physical site in the work order. -/
structure Order where
  obligation : Predicate.Check × Nat
  site : Site

def residual : Predicate.Check × Nat → Bool
  | (.path (.scalar (.stringSlice ..)), _) => true
  | _ => false

/-- The external producer distinguishes static discharge from the residual
range work sent to Why. The independent comparison against Why and SARIF
is additional evidence, outside the native SPARK report reader. -/
structure Printed (reply : Bool) (output : Tools.Generated) (v : View)
    (main : MainReport) (reader : ReaderReport) (orders : List Order) (sarif : List Site) : Prop where
  allowed : v.reply = true → reply = true
  retained : (Job.main v).live main.required
  mainMaps : PrintedMaps main.maps (expectedMaps (.main v))
  mainClaims : PrintedEntries main.dependencies (mainEntries v main.required)
  flow : ∀ status ∈ main.flow, status = "unknown"
  work : (orders.map Order.obligation).Perm (output.indexed.filter residual)
  points : ∀ order ∈ orders, order.site.positive
  diagnostics : main.proof.Perm (orders.map fun order => rangeRow order.site)
  comparison : sarif.Perm (orders.map Order.site)
  readerMaps : PrintedMaps reader.maps (expectedMaps .reader)
  readerClaims : PrintedEntries reader.dependencies readerEntries
  readerRows : ∀ k : Channel, (reader.rows k).Perm (k.required.map expectedResult)
  imported : PrintedMaps reader.imported (expectedMaps .libc)
  importedClaims : reader.importedClaims = []
  importedRows : ∀ k, reader.importedRows k = []

theorem Printed.accepted {reply output v main reader orders sarif}
    (printed : Printed reply output v main reader orders sarif) :
    main.Accepted reply v ∧ reader.Accepted := by
  have spec := report reply v main.required printed.allowed printed.retained
  refine ⟨⟨printed.mainMaps.ok spec.mainMaps, printed.mainClaims.ok spec.mainDependencies,
    printed.flow, ?_⟩, ⟨printed.readerMaps.ok spec.readerMaps, printed.readerClaims.ok spec.readerDependencies,
    fun k => printed_duties (printed.readerRows k) (spec.obligations k),
    printed.imported.ok spec.libcMaps, by rw [printed.importedClaims]; exact spec.libcDependencies,
    printed.importedRows⟩⟩
  intro row mem
  obtain ⟨order, present, rfl⟩ := List.mem_map.mp (printed.diagnostics.mem_iff.mp mem)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, printed.points _ present, rfl⟩

theorem Printed.accounted {reply output v main reader orders sarif}
    (printed : Printed reply output v main reader orders sarif) :
    (main.proof.map MainRow.site).Perm sarif ∧
    (∀ duty : Duty, ((reader.rows duty.channel).map Result.witness).count (some duty) = 1) ∧
    (∀ order ∈ orders, order.obligation ∈ output.indexed ∧ residual order.obligation = true) := by
  refine ⟨?_, all_required printed.accepted.2.rows, ?_⟩
  · have same := printed.diagnostics.map MainRow.site
    rw [List.map_map] at same
    exact same.trans printed.comparison.symm
  · intro order present
    exact List.mem_filter.mp (printed.work.mem_iff.mp (List.mem_map.mpr ⟨order, present, rfl⟩))

end Silver.LocalInput.Policy
