module

public import Silver.ScalarTextAssignmentNative

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.TextAssignment
open Compose Initializers Predicate ApplicationPackages PackageBindings ScalarReadEffects
open OutputStatement NativeText

structure Site (file : OriginalFile) where
  ctx : ParseContext
  before : ApplicationScan
  catalog : Visibility.Catalog
  static : Bodies
  lengths : ConditionGrammar file.prefixBytes

def Site.flow {file} (s : Site file) := s.ctx.flow s.before.scan.facts
def Site.origin {file} (s : Site file) : ReadEffects.Context := ⟨s.ctx, s.catalog, none⟩
noncomputable def Site.grammar {file} (s : Site file) : Grammar file.prefixBytes IntegerOperand :=
  (reachedSource file s.ctx s.catalog ⟨0, 0⟩ (fun f => s.ctx.flow f) s.static s.lengths).integer .allElements s.before.scan.facts

noncomputable def Site.read {file} (s : Site file) := Native.ordinary file s.ctx s.catalog s.before.scan.facts s.static s.lengths

structure Site.Ready {file} (s : Site file) : Prop where
  context : ReachedContext (file := file) s.ctx (fun f => s.ctx.flow f) s.static s.lengths
  compatible : ScalarMetadata.OverlayCompatible s.ctx.scalarNames s.ctx.declarationCount s.before.scan.facts
  path : s.before.scan.facts.path.Bounded
  start : file.first ≤ s.before.scan.position
  bounded : s.before.scan.position ≤ file.prefixBytes.length + 1

theorem Site.Ready.original {file} {s : Site file} (ready : s.Ready) :
    s.grammar.Original (callerAt s.ctx) ExpressionActual.integer := by
  have valid : (reachedSource file s.ctx s.catalog ⟨0, 0⟩ (fun f => s.ctx.flow f) s.static s.lengths).Valid s.ctx
      (fun f => s.ctx.flow f) s.static := by
    unfold reachedSource
    exact reachedDepth_valid ready.context _
  intro p v start bounded source
  exact valid.integer .allElements s.before.scan.facts ready.compatible ready.path start bounded source

def Form.valueStart (text : Source) (named : Nat) (form : Form) : Nat :=
  let after := match form with
    | .whole | .character => named
    | .element i => fixedAfter text i.parsed.after ")" false
  fixedAfter text after ":=" false

def Form.priorReads (origin : ReadEffects.Context) (before : ReadEffect) : Form → ReadEffect
  | .whole | .character => before
  | .element index => unionReads before (ReadEffects.complete origin (.integer index.term) index.parsed.value.entries)

def Payload.updated {file} (p : Payload) (s : Site file) : ApplicationScan :=
  let mask := unionReads (p.form.priorReads s.origin s.before.readEffect) (textReads s.origin p.value)
  let raw := Native.written s.before p.target p.value.after mask
  {raw with scan := bodyToken file.prefixBytes raw.scan (.symbol ";")}

/-- The three selected address shapes all start with the original writable
binding. Only the element form enters the expression reader before :=. -/
inductive AddressAt {file} (s : Site file) (name : ResolvedTextName file.prefixBytes s.ctx s.before.scan.position) : Form → Prop
  | whole (string : name.info.isCharacter = false) (plain : fixedAfter file.prefixBytes name.after "(" false = 0) : AddressAt s name .whole
  | character (typed : name.info.isCharacter = true) : AddressAt s name .character
  | element {c lo stop} (index : ElementTargetAt s.origin s.grammar s.static s.flow s.before.scan.position name c lo stop) :
      AddressAt s name (.element c)

theorem AddressAt.indexSource {file} {s : Site file} {name form} (address : AddressAt s name form) (ready : s.Ready) :
    form.IndexOriginal file (callerAt s.ctx) := by
  cases address with
  | whole | character => trivial
  | element index =>
    have cursor := symbol_extent (name.source.extent ready.bounded).2 index.head.openAt
    have first := ready.start
    have nameAdvance := (name.source.extent ready.bounded).1
    exact ready.original (index.start ▸ (by omega)) (index.start ▸ cursor.2) index.index.source

inductive At {file} (s : Site file) : Payload → ApplicationScan → Prop
  | step (name : ResolvedTextName file.prefixBytes s.ctx s.before.scan.position) (form : Form) (v : Parsed TextReading)
      (selected : Basic.kind file.prefixBytes s.ctx s.before.scan = .assignment) (mutable : name.info.mutable = true)
      (address : AddressAt s name form)
      (start : file.first ≤ form.valueStart file.prefixBytes name.after)
      (bounded : form.valueStart file.prefixBytes name.after ≤ file.prefixBytes.length + 1)
      (rhs : (textGrammar s.ctx s.grammar form.kind).At (form.valueStart file.prefixBytes name.after) v)
      (checked : ∃ checks, (Payload.mk name.target form v).check s.ctx s.static s.flow = some checks)
      (advances : s.before.scan.position < ((Payload.mk name.target form v).updated s).scan.position) :
      At s ⟨name.target, form, v⟩ ((Payload.mk name.target form v).updated s)

theorem At.checked {file} {s : Site file} {p after} (source : At s p after) :
    ∃ checks, p.check s.ctx s.static s.flow = some checks ∧ Predicate.discharged checks = true := by
  cases source with
  | step _ _ _ _ _ _ _ _ _ ok _ => obtain ⟨checks, same⟩ := ok; exact ⟨checks, same, Payload.discharged same⟩

theorem At.fields {file} {s : Site file} {p after} (source : At s p after) :
    after = p.updated s ∧ s.before.scan.position < after.scan.position ∧ after.scan.assigned = true ∧
    after.scan.facts = s.before.scan.facts ∧ after.writes = s.before.writes := by
  cases source with
  | step _ _ _ _ _ _ _ _ _ _ advanced =>
    exact ⟨rfl, advanced, rfl, rfl, by simp only [Payload.updated, Native.written, ApplicationScan.withReadEffect]⟩

theorem At.evaluated {file} {s : Site file} {p after} (source : At s p after) (ready : s.Ready)
    {reached state} (same : SameDeclarations s.static reached)
    (safe : ∀ id body, reached id = some body → ∀ f, body.Sound ((callerAt s.ctx).Allows f))
    (allowed : (callerAt s.ctx).Allows s.flow state) :
    ∃ bytes, p.evaluate s.ctx reached state = some bytes ∧
      Bindings.Fits s.ctx.names.shape state.input (Bindings.put state.values p.target bytes) := by
  cases source with
  | step name form v _ _ address start bounded rhs ok _ =>
    obtain ⟨checks, checked⟩ := ok
    exact Payload.evaluated start bounded rhs (address.indexSource ready) ready.original ready.context.names same safe ready.path allowed checked

attribute [local irreducible] reachedSource checkAt

theorem assignment_token {text : Source} {p} (bound : p ≤ text.length + 1) (positive : fixedAfter text p ":=" false ≠ 0) :
    p < fixedAfter text p ":=" false ∧ fixedAfter text p ":=" false ≤ text.length + 1 :=
  ⟨Expressions.model_fixed_advances _ _ _ _ bound (by decide) positive, fixedAfter_result_bound _ _ _ _ (by decide)⟩

theorem character_read {file} {s : Site file} (ready : s.Ready) {targetAfter : Nat}
    (low : file.first ≤ targetAfter) (high : targetAfter ≤ file.prefixBytes.length + 1)
    (accepted : (s.read.character (fixedAfter file.prefixBytes targetAfter ":=" false)).after ≠ 0) :
    let p := fixedAfter file.prefixBytes targetAfter ":=" false
    ∃ v, file.first ≤ p ∧ p ≤ file.prefixBytes.length + 1 ∧
      CharacterReading s.origin s.grammar s.static s.flow p v (s.read.character p) ∧
      v.value.term.term.inferLength (TextNames.ofBindings s.ctx.names) (callerAt s.ctx)
        (checkAt (expressionActualOps (callerAt s.ctx)) v.value.entries s.static) s.flow = some oneCharacter := by
  let p := fixedAfter file.prefixBytes targetAfter ":=" false
  let integer := fun i => integerResult s.origin s.static s.flow (s.grammar.read i)
  have positive : (CharacterAtom.read file.prefixBytes s.ctx integer p).after ≠ 0 := accepted
  have span := assignment_token high (Native.char_positive positive)
  have start : file.first ≤ p := Nat.le_trans low (Nat.le_of_lt span.1)
  obtain ⟨v, read⟩ := read_character_original s.origin s.grammar s.static s.flow ready.context.names ready.original p start span.2 positive
  have one := original_character_length span.2 read.source ready.context.names (callerAt s.ctx) _ s.flow read.inferred
  exact ⟨v, start, span.2, read, one ▸ read.inferred⟩

theorem complete_finish {file} {s : Site file} {p : Payload} {mask : ReadEffect} {endPos}
    (position : endPos = p.value.after)
    (reads : mask = unionReads (p.form.priorReads s.origin s.before.readEffect) (textReads s.origin p.value))
    (accepted : (Basic.finish file.prefixBytes s.before (Native.written s.before p.target endPos mask)).scan.position ≠ 0) :
    Basic.finish file.prefixBytes s.before (Native.written s.before p.target endPos mask) = p.updated s ∧
      s.before.scan.position < (p.updated s).scan.position := by
  subst endPos mask
  let raw := Native.written s.before p.target p.value.after
    (unionReads (p.form.priorReads s.origin s.before.readEffect) (textReads s.origin p.value))
  have progress : s.before.scan.position < (bodyToken file.prefixBytes raw.scan (.symbol ";")).position := by
    by_cases stalled : (bodyToken file.prefixBytes raw.scan (.symbol ";")).position ≤ s.before.scan.position
    · apply False.elim
      apply accepted
      change (Basic.finish file.prefixBytes s.before raw).scan.position = 0
      rw [Basic.finish, ite_eq_left stalled]
      rfl
    · omega
  exact ⟨ite_eq_right (Nat.not_le_of_lt progress), progress⟩

end Silver.ScalarFunctions.Occurrence.Mixed.TextAssignment
