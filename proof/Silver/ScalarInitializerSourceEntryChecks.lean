module

public import Silver.ScalarInitializerSourceCheckScan
public import Silver.ScalarInitializerSourceClosedEntry

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer Compose

/-- The block ends at the written begin. Its original rows provide both the
checks compiled for the declarations and the values actually installed in
this invocation. -/
structure ObjectElaboration (file : OriginalFile) (ctx : EntryContext) (initial : Facts)
    (args : Inputs) (stores : Stores) (result : StoredBlock) (rawChecks : Option (List Predicate.Check)) : Prop where
  beginToken : fixedAfter file.prefixBytes result.control.position "begin" true ≠ 0
  formed : Formed ctx initial result.rows
  admitted : checkDeclarations ctx initial result.rows = some result.facts
  prefixAtBegin : StoredPrefix file ctx result.control result.facts
  obligations : ∃ checks, rawChecks = some checks ∧ ∀ check ∈ checks, check.InFragment
  execution : ∃ out, executeDeclarations args stores result.rows = some out ∧ result.facts.Fits args out ∧
    Extends initial stores result.facts out ∧ Trace ctx args initial stores result.rows result.facts out

theorem StoredObjectsAt.elaboration {region file arguments ctx s readers state initial result}
    (source : StoredObjectsAt region file arguments ctx s readers state initial result)
    (layout : s.layout = localLayout) (earlier : EarlierBodiesReady ctx.schema s.earlier)
    (original : ∀ {state before r}, StoredPrefix file ctx state before →
      StoredObject.ReadBy file arguments state before ctx s (readers state before) r →
      r.Original file state (s.caller ctx before) (readers state before))
    (start : file.first ≤ state.position) (bounded : state.position ≤ file.prefixBytes.length + 1)
    (seed : StoredPrefix file ctx state initial) {args stores} (entry : Inputs.Fits args ctx)
    (fit : Facts.Fits initial args stores) : ObjectElaboration file ctx initial args stores result
      (readStoredChecks region file arguments ctx s readers state initial) := by
  obtain ⟨formed, admitted, finalPrefix, execution⟩ := source.execute layout earlier original start bounded seed entry fit
  exact ⟨source.beginToken.2, formed, admitted, finalPrefix,
    source.sourceChecks layout earlier original start bounded seed entry fit, execution⟩

/-- Function and procedure bodies scan local declarations before binding
the actuals. The selected earlier definitions and formal-name mask are the
same in the raw check list and the execution at this invocation. -/
theorem ClosedHeaderAt.elaboration {file : OriginalFile} {outer arguments proc frame}
    (header : ClosedHeaderAt file.prefixBytes outer arguments proc frame)
    (valid : Expressions.ValidState file.prefixBytes outer) (start : file.first ≤ frame.position)
    (prior : ExpressionFunctions.Prefix) {schema : StateSchema} (safe : prior.Valid schema)
    (readers : ParserState → Facts → StoredReaders file) {result}
    (original : let s := closedObjectScope frame proc prior
      ∀ {state before r}, StoredPrefix file closedContext state before →
        StoredObject.ReadBy file arguments state before closedContext s (readers state before) r →
        r.Original file state (s.caller closedContext before) (readers state before))
    (read : readStoredObjects .closedLocal file arguments closedContext (closedObjectScope frame proc prior)
      readers frame emptyFacts = some result) :
    ObjectElaboration file closedContext emptyFacts closedInputs (freshStores emptyFrame) result
      (readStoredChecks .closedLocal file arguments closedContext (closedObjectScope frame proc prior) readers frame emptyFacts) := by
  let s := closedObjectScope frame proc prior
  have bodies : EarlierBodiesReady closedContext.schema s.earlier := by
    refine ⟨fun _ _ _ => rfl, ?_⟩
    intro _ _ id body selected allowed
    exact ExpressionFunctions.Prefix.closed_sound safe (id := id) selected allowed
  obtain ⟨bounded, seed⟩ := header.entry valid
  exact (readStoredObjects_source read).elaboration rfl bodies original start bounded seed closedInputs_fit (emptyFacts_fits _)

private theorem argumentFollowingBound {text : Silver.Source} {state next fallback}
    (arg : ArgumentAt text state fallback next) : next.position ≤ text.length + 1 := by
  cases arg with
  | argument parts _ _ _ _ =>
    change _ ≤ _
    have ending := argumentParts_following text state
    rw [parts] at ending
    exact ending ▸ fixedAfter_result_bound text _ ";" false (by decide)

def readAfterArgumentChecks (file : OriginalFile) (ctx : EntryContext) (s : Scope)
    (readers : ParserState → Facts → StoredReaders file) (header cursor : ParserState) (initial : Facts) :
    Option (List Predicate.Check) :=
  let row := argumentRow file header cursor
  (readStoredChecks .main file true ctx s readers cursor (row.next ctx initial ())).map
    ((row.initializerChecks ctx initial).map .path ++ ·)

/-- First_Or_Default contributes the first declaration and its raw String
checks. All later RHSs see the selected argument for the current process
invocation, including the source fallback and the invalid-input case. -/
theorem StoredObjectsAt.afterMainArgument {file : OriginalFile} {header cursor : ParserState} {fallback}
    {schema : StateSchema} (valid : schema.Valid) (globals : Integer.Analysis) (bits : Boolean.Analysis)
    (raw : Arguments.Runtime.Arguments) {initial : Facts} {stores : Stores}
    (base : StoredPrefix file (mainContext schema globals bits false) header initial)
    (fit : initial.Fits (sourceMainInputs schema (some fallback) raw) stores)
    (argument : readArgument file.prefixBytes header = some (fallback, cursor))
    (start : file.first ≤ cursor.position) {s : Scope} (layout : s.layout = localLayout)
    (earlier : EarlierBodiesReady schema s.earlier) {readers result}
    (original : let ctx := mainContext schema globals bits true
      ∀ {state before r}, StoredPrefix file ctx state before →
        StoredObject.ReadBy file true state before ctx s (readers state before) r →
        r.Original file state (s.caller ctx before) (readers state before))
    (source : let ctx := mainContext schema globals bits true
      StoredObjectsAt .main file true ctx s readers cursor ((argumentRow file header cursor).next ctx initial ()) result) :
    ObjectElaboration file (mainContext schema globals bits true) initial
      (sourceMainInputs schema (some fallback) raw) stores (result.withHead (argumentRow file header cursor))
      (readAfterArgumentChecks file (mainContext schema globals bits true) s readers header cursor initial) := by
  let ctx := mainContext schema globals bits true
  let args := sourceMainInputs schema (some fallback) raw
  let d := argumentRow file header cursor
  have arg := argument_source_row (file := file) (ctx := ctx) rfl base.texts.names argument
  have entry := sourceMainInputs_fit valid globals bits (some fallback) raw
  have seed := arg.storedPrefix base.scalars base.bits base.arrays base.texts.metadata base.subtypes rfl rfl base.reader.scalars
  obtain ⟨v, read, matched, nextFit, kept, _⟩ := Declaration.execute entry fit arg.form arg.admitted
  have tail := source.elaboration layout earlier original start (argumentFollowingBound arg.source) seed entry nextFit
  have headOrder : ∀ other ∈ result.rows, d.site.unit = other.site.unit ∧ d.site.span.after ≤ other.site.span.first := by
    intro other member
    obtain ⟨unit, following⟩ := source.locations other member
    exact ⟨unit.symm, following⟩
  have formed : Formed ctx initial (d :: result.rows) :=
    ⟨arg.form, headOrder, fun a h => by cases Option.some.inj (arg.admitted.symm.trans h); exact tail.formed⟩
  have checked : checkDeclarations ctx initial (d :: result.rows) = some result.facts := by
    change ((d.admit ctx initial).bind _) = _
    rw [arg.admitted]
    exact tail.admitted
  obtain ⟨out, ran, finalFit, restKept, trace⟩ := tail.execution
  obtain ⟨checks, collected, fragment⟩ := tail.obligations
  refine ⟨tail.beginToken, formed, checked, tail.prefixAtBegin, ?_,
    out, ?_, finalFit, kept.trans restKept, .step arg.admitted read matched nextFit trace⟩
  · refine ⟨(d.initializerChecks ctx initial).map .path ++ checks, ?_, ?_⟩
    · simp only [readAfterArgumentChecks, collected, Option.map_some, d, ctx]
    · intro check member
      rcases List.mem_append.mp member with first | later
      · obtain ⟨schema, present, rfl⟩ := List.mem_map.mp first
        exact List.all_eq_true.mp (d.initializerChecks_discharge arg.form arg.admitted) schema present
      · exact fragment _ later
  · change ((d.read args stores).bind _) = some out
    rw [show d.read args stores = some v from read, Option.bind_some, ite_eq_left (d.target.conforms_of_match _ _ _ matched)]
    exact ran

/-- A single-unit Main header starts with empty stores. Its context cursor
still points into the original bytes when it enters the declaration loop. -/
theorem singleMainObjects {bytes : Silver.Source} {position contextFirst : Nat} {s : Scope} {readers result}
    (first : 1 ≤ position) (bounded : position ≤ bytes.length + 1)
    (layout : s.layout = localLayout) (earlier : EarlierBodiesReady [] s.earlier)
    (original : let ctx := mainContext [] .empty {} false
      ∀ {state before r}, StoredPrefix (.single bytes) ctx state before →
        StoredObject.ReadBy (.single bytes) false state before ctx s (readers state before) r →
        r.Original (.single bytes) state (s.caller ctx before) (readers state before))
    (read : readStoredObjects .main (.single bytes) false (mainContext [] .empty {} false) s readers
      {Compose.initialState with position, contextFirst} emptyFacts = some result) (raw : Arguments.Runtime.Arguments) :
    ObjectElaboration (.single bytes) (mainContext [] .empty {} false) emptyFacts
      (sourceMainInputs [] none raw) (freshStores emptyFrame) result (readStoredChecks .main (.single bytes) false
        (mainContext [] .empty {} false) s readers {Compose.initialState with position, contextFirst} emptyFacts) := by
  have valid : StateSchema.Valid [] := by simp [StateSchema.Valid]
  exact (readStoredObjects_source read).elaboration layout earlier original first bounded
    (singleMainStoredPrefix bytes position contextFirst [] .empty {})
    (sourceMainInputs_fit valid .empty {} none raw) (emptyFacts_fits _)

theorem singleMainArgumentObjects {bytes : Silver.Source} {position contextFirst : Nat} {cursor fallback}
    (arg : readArgument bytes {Compose.initialState with position, contextFirst} = some (fallback, cursor))
    {s : Scope} (layout : s.layout = localLayout) (earlier : EarlierBodiesReady [] s.earlier) {readers result}
    (original : let ctx := mainContext [] .empty {} true
      ∀ {state before r}, StoredPrefix (.single bytes) ctx state before →
        StoredObject.ReadBy (.single bytes) true state before ctx s (readers state before) r →
        r.Original (.single bytes) state (s.caller ctx before) (readers state before))
    (read : let ctx := mainContext [] .empty {} true
      let row := argumentRow (.single bytes) {Compose.initialState with position, contextFirst} cursor
      readStoredObjects .main (.single bytes) true ctx s readers cursor (row.next ctx emptyFacts ()) = some result)
    (raw : Arguments.Runtime.Arguments) :
    ObjectElaboration (.single bytes) (mainContext [] .empty {} true) emptyFacts
      (sourceMainInputs [] (some fallback) raw) (freshStores emptyFrame)
      (result.withHead (argumentRow (.single bytes) {Compose.initialState with position, contextFirst} cursor))
      (readAfterArgumentChecks (.single bytes) (mainContext [] .empty {} true) s readers
        {Compose.initialState with position, contextFirst} cursor emptyFacts) := by
  have valid : StateSchema.Valid [] := by simp [StateSchema.Valid]
  have start : 1 ≤ cursor.position := by
    have written := readArgument_iff.mp arg
    cases written with
    | argument _ _ following _ _ => exact Nat.pos_of_ne_zero following
  exact (readStoredObjects_source read).afterMainArgument valid .empty {} raw
    (singleMainStoredPrefix bytes position contextFirst [] .empty {}) (emptyFacts_fits _) arg start layout earlier original

end Silver.ScalarFunctions.Initializers
