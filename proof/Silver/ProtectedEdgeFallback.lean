module

public import Silver.ProtectedEdgeSites
public import Silver.ScalarInitializerSingleArgumentTokens

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Locking
open Compose Predicate PackageBindings ApplicationPackages
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ControlBlocks ProcedureCallNative

/-- In a qualified head the first identifier is followed by a dot. The
protected resolver requires a valid qualifier even when the outermost
identifier is the package name. -/
private theorem head_shape {text ctx catalog locals position id after}
    (head : HeadAt text ctx catalog locals position id after) :
    let endName := nameAfter text.bytes (skipAt text.bytes position)
    QualifiedNames.singleDot text.bytes (skipAt text.bytes endName) ∨ endName = after := by
  let bytes := text.bytes
  let last := nameAfter bytes (skipAt bytes position)
  by_cases dot : QualifiedNames.singleDot bytes (skipAt bytes last)
  · exact .inl dot
  right
  have bare : (QualifiedNames.read bytes position).after ≠ 0 →
      (QualifiedNames.read bytes position).after = last ∧
      (QualifiedNames.read bytes position).qualifierFirst = 0 := by
    unfold QualifiedNames.read
    dsimp only
    split
    · exact fun absent => (absent rfl).elim
    · have notQualified : ¬QualifiedNames.singleDot bytes
          (QualifiedNames.skip bytes (QualifiedNames.nameAfter bytes (QualifiedNames.skip bytes position))) := dot
      rw [ite_eq_right notQualified]
      exact fun _ => ⟨rfl, rfl⟩
  rcases head with ⟨_, _, selected⟩ | ⟨_, ref, pre, original, visible, _, endAt⟩
  · have valid := (of_decide_eq_true (Bool.and_eq_true_iff.mp selected.head.2.1.1).1).2.2.2.1
    change 0 < (QualifiedNames.read bytes position).qualifierFirst at valid
    rw [(bare selected.head.1).2] at valid
    exact False.elim (Nat.lt_irrefl _ valid)
  · have equal := QualifiedNames.read_complete original
    have got := bare (equal ▸ visible.1)
    exact got.1.symm.trans ((congrArg QualifiedNames.Reference.after equal).trans endAt)

private theorem bare_cursor {c read start parsed entries checked out}
    (source : ProcedureCallNative.CallAt c read start parsed entries checked out) :
    c.openAt ≠ 0 ∨ out.scan.position = c.after := by
  obtain ⟨_, _, opening, parsedRows, _, result, _⟩ := source
  cases opening with
  | actuals _ _ _ _ opened => exact .inl opened
  | bare count _ =>
    right
    simp only [Invocation.slots, slots, count, List.range'_zero] at parsedRows
    cases parsedRows
    rw [result]
    rfl

attribute [local irreducible] run resolver

/-- No accepted procedure statement can look like an assignment to the
outer wrapper. For a bare name the next token must open the actuals or
terminate the statement. Neither token can start with a colon. -/
private theorem no_assignment {file} {s : Sources file} {c out} (t : Trace s c out) :
    (ApplicationBasic.Frame.mk c.site.text c.site.ctx c.site.before c.site.catalog c.site.locals).rhs = 0 := by
  let bytes := c.site.text.bytes
  let last := nameAfter bytes (skipAt bytes c.site.before.scan.position)
  have bound : last ≤ bytes.length + 1 := QualifiedNames.nameAfter_bounds _ _
  apply Classical.byContradiction
  intro present
  have colon : lowercase (Cursor.byteAt bytes (skipAt bytes last)) = 58 :=
    Initializers.MainPhysical.Single.fixedHead (word := ":=") (flag := false) bound (by decide) present
  rcases head_shape t.header with dot | endAt
  · have dotByte : Cursor.byteAt bytes (skipAt bytes last) = 46 := dot.2.2.1
    rw [dotByte] at colon
    exact absurd colon (by decide)
  · change last = c.after at endAt
    rw [endAt] at bound colon
    rcases bare_cursor t.call with openAt | terminated
    · have left : lowercase (Cursor.byteAt bytes (skipAt bytes c.after)) = 40 :=
        Initializers.MainPhysical.Single.fixedHead (word := "(") (flag := false) bound (by decide) openAt
      exact absurd (left.symm.trans colon) (by decide)
    · have live : out.scan.position ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt t.advances)
      rw [t.semicolon] at live
      change fixedAfter bytes (run c (originalRead s)).scan.position ";" false ≠ 0 at live
      rw [terminated] at live
      have semicolon : lowercase (Cursor.byteAt bytes (skipAt bytes c.after)) = 59 :=
        Initializers.MainPhysical.Single.fixedHead (word := ";") bound (by decide) live
      exact absurd (semicolon.symm.trans colon) (by decide)

/-- A procedure accepted through Basic_Body used the same resolver as the
outer wrapper. Once that wrapper was enabled the resolved ordinal could
not be a protected operation or an earlier acquiring wrapper. -/
private theorem fallback_ordinary {file} {s : Sources file} {site id payload out calls}
    (source : ProcedureCall.Original s site id payload out)
    (fallback : ApplicationBasic.Fallthrough calls ⟨site.text, site.ctx, site.before, site.catalog, site.locals⟩)
    (allowed : site.catalog.allowsProtectedCalls = true) (owned : site.catalog.library.protectedObject ≠ {}) :
    ApplicationBasic.acquiring site.catalog id = false := by
  cases source with
  | @statement c out trace =>
    let f : ApplicationBasic.Frame := ⟨c.site.text, c.site.ctx, c.site.before, c.site.catalog, c.site.locals⟩
    have enabled : f.enabled = true := Bool.and_eq_true_iff.mpr ⟨allowed, decide_eq_true owned⟩
    have permission : f.input.allowProcedureCalls = true := trace.enabled
    have assignment : f.rhs = 0 := no_assignment trace
    have chosen : resolver.eval f.text f.ctx f.catalog f.procedures f.input.scan.position = some (c.id, c.after) :=
      (resolve_iff trace.originBound).mpr trace.header
    cases fallback with
    | disabled blocked => exact False.elim (Bool.noConfusion (enabled.symm.trans blocked))
    | noTarget _ assigned | noGetter _ assigned => exact False.elim (assigned assignment)
    | noCalls _ _ denied => exact False.elim (Bool.noConfusion (permission.symm.trans denied))
    | noProcedure _ _ _ missing => rw [missing] at chosen; contradiction
    | ordinaryProcedure _ _ _ id after found ordinary =>
      have same : c.id = id := congrArg Prod.fst (Option.some.inj (chosen.symm.trans found))
      rw [same]
      exact ordinary

private theorem library_bounds {file} {s : Sources file} {site id payload out}
    (source : ProcedureCall.Original s site id payload out) :
    ∀ index, id = .libraryProcedure index → 0 < index ∧ index ≤ site.catalog.library.completed := by
  cases source with
  | @statement c out trace =>
    intro index equal
    have signature := original_signature (c := c) trace.header
    rw [equal] at signature
    exact ⟨signature.1, signature.2.1⟩

/-- Selection uses the exact earlier table available at this leaf, prior
to installation of its enclosing ordinary routine. -/
def AcquiringAt (catalog : Visibility.Catalog) (id : Nat) : Prop :=
  0 < id → id ≤ catalog.library.completed →
    catalog.allowsProtectedCalls = true ∧ catalog.library.protectedObject ≠ {} ∧
      ApplicationBasic.acquiring catalog (.libraryProcedure id) = true

theorem SiteTrace.keeps {file readers catalog before code after getters}
    (trace : SiteTrace file readers catalog before code after getters) : before = true → after = true := by
  induction trace with
  | empty | ordinary | procedure => exact fun h => h
  | getter | acquiring => exact fun _ => rfl
  | append _ _ first second | conditional _ _ first second => exact fun h => second (first h)
  | iteration _ child => exact child

theorem SiteTrace.getter_flag {file readers catalog before code after getters id}
    (trace : SiteTrace file readers catalog before code after getters) : id ∈ getters → after = true := by
  induction trace with
  | empty | ordinary | procedure => exact fun h => (List.not_mem_nil h).elim
  | getter | acquiring => exact fun _ => rfl
  | append _ next first second | conditional _ next first second =>
    intro member
    exact (List.mem_append.mp member).elim (fun h => next.keeps (first h)) second
  | iteration _ child => exact child

theorem SiteTrace.procedure_flag {file readers catalog before code after getters id}
    (trace : SiteTrace file readers catalog before code after getters) :
    CallsProcedure id code → AcquiringAt catalog id → after = true := by
  induction trace with
  | empty | ordinary => exact fun impossible => impossible.elim
  | getter | acquiring => exact fun _ _ => rfl
  | @procedure site chosen payload _ fallback source =>
    intro called active
    cases chosen with
    | localProcedure =>
      rcases called with h | h <;> exact h.elim
    | libraryProcedure index =>
      rcases called with equal | h
      · change index = id at equal
        subst index
        obtain ⟨pos, bound⟩ := library_bounds source id rfl
        obtain ⟨allowed, owned, acquired⟩ := active pos bound
        exact False.elim (Bool.noConfusion (acquired.symm.trans (fallback_ordinary source fallback allowed owned)))
      · exact h.elim
  | append _ next first second =>
    intro called active
    rcases (calls_append _ _ _).mp called with head | tail
    · exact next.keeps (first head active)
    · exact second tail active
  | conditional _ next first second =>
    intro called active
    rcases called with left | right | impossible
    · exact next.keeps (first left active)
    · exact second right active
    · exact impossible.elim
  | iteration _ child =>
    intro called active
    rcases called with inside | impossible
    · exact child inside active
    · exact impossible.elim

end Silver.Packages.ProtectedObjects.Locking
