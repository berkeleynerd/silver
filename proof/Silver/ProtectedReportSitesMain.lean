module

public import Silver.ProtectedReportSitesPackage

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ReportSites
open Compose Predicate ApplicationPackages PackageBindings ScalarReadEffects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Initializers ControlBlocks

set_option maxRecDepth 4096

open MainPhysical MainWalk
attribute [local irreducible] unionCallees ReadEffects.complete

namespace Target

def InArray (x : Target) : ArrayReading → Prop
  | .integers a => ∃ row ∈ a.rows, x.Operand (.integer row.1.term) row.1.parsed.value.entries
  | .booleans a => ∃ row ∈ a.rows, x.Operand (.boolean row.1.term) row.1.parsed.value.entries

def InObject (x : Target) : StoredObject → Prop
  | .integer r => x.Operand (.integer r.value.original.value.term) r.value.original.value.entries
  | .boolean r => x.Operand (.boolean r.value.original.value.term) r.value.original.value.entries
  | .array r => x.InArray r
  | .text _ r => x.TextOperand r.value

def InFields (uses : Names.OperationSet) (callees : RoutineSet) : Target → Prop
  | .runtime op => uses.get op = true
  | .routine id => Locking.HasCallee callees id

def AtParser (x : Target) (s : ParserState) : Prop :=
  x.InFields s.directUses s.directCallees

private theorem after_query {op : Names.Operation} {uses : Names.OperationSet} {query : Bool}
    (site : uses.get op = true ∨ op = .validity ∧ query = true) :
    (uses.withValidityQuery query).get op = true := by
  rcases site with old | ⟨rfl, matched⟩
  · cases op <;> first | exact old | exact Bool.or_eq_true_iff.mpr (.inl old)
  · exact Bool.or_eq_true_iff.mpr (.inr matched)

private theorem read_fields {x uses callees query added}
    (site : InFields uses callees x ∨ ReadBy query added x) :
    x.InFields (uses.withValidityQuery query) (unionCallees callees added) := by
  cases x with
  | runtime => exact after_query site
  | routine => exact site.elim (fun old => callee_left old _) (callee_right _)

private theorem array_component {x : Target} {r : ArrayReading} (site : x.InArray r)
    (ctx : ReadEffects.Context) :
    ∃ e ∈ r.effects, x.ReadBy e.queriesValidity e.directCallees := by
  cases r with
  | integers a =>
    obtain ⟨row, member, operand⟩ := site
    exact ⟨componentEffects .integer row.1, List.mem_map.mpr ⟨row, member, rfl⟩, source_read operand ctx⟩
  | booleans a =>
    obtain ⟨row, member, operand⟩ := site
    exact ⟨componentEffects .boolean row.1, List.mem_map.mpr ⟨row, member, rfl⟩, source_read operand ctx⟩

theorem object_fields {file arguments state before ctx s g} {r : StoredObject} {x : Target}
    (read : r.ReadBy file arguments state before ctx s g) (caller : Occurrence.Caller)
    (site : x.AtParser state ∨ x.InObject r) :
    x.AtParser (r.control file state caller) := by
  let origin : ReadEffects.Context := ⟨contextOf ⟨state, false, false⟩, s.catalog, none⟩
  cases r with
  | integer i =>
    apply read_fields
    exact site.imp_right (fun h => source_read h origin)
  | boolean b =>
    apply read_fields
    exact site.imp_right (fun h => source_read h origin)
  | text kind t =>
    have original := (readTextObject_iff.mp read).originalReads
    simp only [AtParser, StoredObject.control, TextObjectRead.nextState, bindingUses_eq, original]
    apply read_fields
    exact site.imp_right (fun h => text_read h ⟨textObjectContext file.prefixBytes state, s.catalog, none⟩)
  | array a =>
    simp only [AtParser, StoredObject.control, ArrayReading.nextControl, bindingUses_eq]
    cases x with
    | runtime op =>
      apply after_query
      rcases site with prior | here
      · exact .inl prior
      · obtain ⟨e, member, valid, queried⟩ := array_component here origin
        exact .inr ⟨valid, List.any_eq_true.mpr ⟨e, member, queried⟩⟩
    | routine id =>
      apply fold_callee DeclarationEffects.directCallees a.effects state.directCallees
      rcases site with prior | here
      · exact .inl prior
      · exact .inr (array_component here origin)

end Target

/-- Main owns its object declarations and body. A Main-local procedure
has its own one-based slot and does not add to Main's own runtime uses. -/
inductive DeclarationOwner
  | main (x : Target)
  | localProcedure (id : Nat) (op : Names.Operation)

namespace DeclarationOwner

def LocalUse (table : ProcedureBindings.Metadata) (id : Nat) (op : Names.Operation) : Prop :=
  0 < id ∧ id ≤ table.items.length ∧ op ≠ .argument ∧
    (ProcedureBindings.signature table id).effects.directUses.get op = true

def Stored (s : ParserState) : DeclarationOwner → Prop
  | .main x => x.AtParser s
  | .localProcedure id op => LocalUse s.procedures id op

variable {q : DeclarationOwner} {s t : ParserState}

private theorem preserved (uses : t.directUses = s.directUses)
    (callees : t.directCallees = s.directCallees) (items : t.procedures.items = s.procedures.items)
    (old : q.Stored s) : q.Stored t := by
  cases q with
  | main =>
    simp only [Stored, Target.AtParser, uses, callees]
    exact old
  | localProcedure =>
    simp only [Stored, LocalUse, ProcedureBindings.signature, items]
    exact old

private theorem type_keeps {text arguments kind} (read : readMainType text arguments s = some (kind, t))
    (old : q.Stored s) : q.Stored t := by
  dsimp only [readMainType] at read
  split at read
  · rename_i selected
    cases read
    have shape := array_type_declaration_fields (array_type_declaration_sound _ _ _ selected)
    rw [shape]
    exact preserved rfl rfl rfl old
  · split at read
    · rename_i selected
      cases read
      have source := subtype_declaration_sound _ _ _ selected
      generalize selectedState : subtypeDeclarationAt text s arguments = after at source ⊢
      cases source
      exact preserved rfl rfl rfl old
    · contradiction

private theorem local_keeps {table later : ProcedureBindings.Metadata} {item : ProcedureBindings.Signature}
    {id op} (items : later.items = table.items ++ [item]) (old : LocalUse table id op) : LocalUse later id op := by
  obtain ⟨positive, bound, allowed, present⟩ := old
  refine ⟨positive, ?_, allowed, ?_⟩
  · rw [items, List.length_append]; omega
  · simp only [ProcedureBindings.signature, items, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : id - 1 < table.items.length)]
    simpa only [ProcedureBindings.signature, List.getD_eq_getElem?_getD] using present

private theorem local_added {table : ProcedureBindings.Metadata} {previous : List ProcedureBindings.Signature}
    {item : ProcedureBindings.Signature} {op}
    (items : table.items = previous ++ [item]) (allowed : op ≠ .argument)
    (present : item.effects.directUses.get op = true) :
    LocalUse table (previous.length + 1) op := by
  refine ⟨Nat.succ_pos _, by rw [items, List.length_append]; exact Nat.le_refl _, allowed, ?_⟩
  simpa only [ProcedureBindings.signature, items, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_refl previous.length), Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some] using present

private theorem procedure_fields {p : MainWalk.Program} {s : MainWalk.Cursor} {next : ParserState}
    {d : Ordinary.LocalProcedure} {lengths after}
    (unit : d.file = p.file) (selected : p.choose s = some (.procedure next))
    (original : Ordinary.ProcedureAt d s.parser p.arguments s.functions s.procedures
      (procedureHeaderFrame d.file.prefixBytes s.parser p.arguments) lengths after)
    (observed : Ordinary.ProcedureObservations p.procedure d.file.prefixBytes s.parser p.arguments
      d.locals.control d.bound d.ready after)
    (source : q.Stored s.parser ∨ ∃ op,
      q = .localProcedure (s.parser.procedures.items.length + 1) op ∧
        Target.InBlock (.runtime op) d.statements) : q.Stored next := by
  obtain ⟨rfl, ok⟩ := MainDispatch.choose_source selected
  rw [← unit] at ok ⊢
  let text := d.file.prefixBytes
  let h := procedureHeaderFrame text s.parser p.arguments
  let item := {procedureSourceEntry h (procedureNameFirst text s.parser) (procedureNameAfter text s.parser) with
    effects := after.completedEffects}
  have pool := procedureHeader_pool original.outerValid.procedures original.outerValid.2.2.2.2.2.2.2.1
    original.outerValid.arrayTypes (ProcedureBodyNative.declaration_stages ok).2.1
  have items : (ProcedureBodyNative.declaration p.procedure text s.parser p.arguments).procedures.items =
      s.parser.procedures.items ++ [item] := by
    rw [(observed.successfulEnding ok).2.2.2.2.2.2.2.2]
    change (procedureHeaderParameters text s.parser p.arguments).procedures.items ++ [item] = _
    rw [pool.items]
  rcases source with old | ⟨op, rfl, site⟩
  · cases q with
    | main =>
      rw [(observed.successfulEnding ok).2.2.2.2.2.2.2.2]
      exact old
    | localProcedure => exact local_keeps items old
  · apply local_added items
    · rintro rfl
      exact Target.no_argument _ site
    · exact ((Target.ordinary_transfer original.body emptyRoutineSet_length).2 (.inr site)).runtime

theorem step_keeps {p s next row checks} (source : MainWalk.Step p s next row checks)
    (old : q.Stored s.parser) : q.Stored next.parser := by
  cases source with
  | object r _ =>
    cases q with
    | main => exact Target.object_fields r.property _ (.inl old)
    | localProcedure =>
      have eq := (MainCatalog.objectFields p.file s.parser ((p.scope s).caller p.context s.facts) r.val).procedures
      change LocalUse (r.val.control p.file s.parser ((p.scope s).caller p.context s.facts)).procedures _ _
      rw [eq]
      exact old
  | typeDecl selected => exact type_keeps (MainDispatch.choose_source selected) old
  | @ordinary next d lengths after unit selected original observed =>
    obtain ⟨rfl, ok⟩ := MainDispatch.choose_source selected
    rw [← unit] at ok ⊢
    rw [(observed.installed original ok).2.2.2.2.2.2.2.2]
    exact preserved rfl rfl rfl old
  | procedure _ unit selected original observed =>
    exact procedure_fields unit selected original observed (.inl old)
  | expression original selected =>
    obtain ⟨rfl, _⟩ := MainDispatch.choose_source selected
    rw [original.installed]
    exact preserved rfl rfl rfl old

/-- A declaration site is attached to the selected Main scanner arm at
the actual cursor, before the begin marker. A local slot is obtained by
counting preceding declarations of procedures only. -/
inductive Here (p : MainWalk.Program) : MainWalk.Cursor → MainWalk.Cursor → DeclarationOwner → Prop
  | object {s : MainWalk.Cursor} (r : p.Object s) (selected : p.choose s = some (.object r)) {x : Target}
      (site : x.InObject r.val) : Here p s (p.afterObject s r) (.main x)
  | procedure {s : MainWalk.Cursor} {next} (d : Ordinary.LocalProcedure) {lengths after} (unit : d.file = p.file)
      (selected : p.choose s = some (.procedure next))
      (original : Ordinary.ProcedureAt d s.parser p.arguments s.functions s.procedures
        (procedureHeaderFrame d.file.prefixBytes s.parser p.arguments) lengths after)
      (observed : Ordinary.ProcedureObservations p.procedure d.file.prefixBytes s.parser p.arguments
        d.locals.control d.bound d.ready after)
      {op} (site : Target.InBlock (.runtime op) d.statements) :
      Here p s {s with parser := next, procedures := d.append s.functions s.procedures after}
        (.localProcedure (s.parser.procedures.items.length + 1) op)

theorem Here.stored {p s next} (source : Here p s next q) : q.Stored next.parser := by
  cases source with
  | object r _ site => exact Target.object_fields r.property _ (.inr site)
  | procedure _ unit selected original observed site =>
    exact procedure_fields unit selected original observed (.inr ⟨_, rfl, site⟩)

theorem walk_keeps {p observed s final rows checks} (walk : MainWalk.Walk p observed s final rows checks)
    (prior : q.Stored s.parser) : q.Stored final.parser := by
  induction walk with
  | done => exact prior
  | next _ _ _ step _ ih => exact ih (step_keeps step prior)

inductive InScan (p : MainWalk.Program) (q : DeclarationOwner) : MainWalk.Cursor → MainWalk.Cursor → Prop
  | here {s : MainWalk.Cursor} {middle final rows checks} (started : s.parser.position ≠ 0)
      (declaration : fixedAfter p.file.prefixBytes s.parser.position "begin" true = 0)
      (source : Here p s middle q)
      (suffix : MainWalk.Walk p (OperandInputs (PhysicalText.objectReaders p.file) p) middle final rows checks) :
      InScan p q s final
  | later {s : MainWalk.Cursor} {middle final row checks} (started : s.parser.position ≠ 0)
      (declaration : fixedAfter p.file.prefixBytes s.parser.position "begin" true = 0)
      (step : MainWalk.Step p s middle row checks) (site : InScan p q middle final) : InScan p q s final

theorem InScan.stored {p s final} (site : InScan p q s final) : q.Stored final.parser := by
  induction site with
  | here _ _ source suffix => exact walk_keeps suffix source.stored
  | later _ _ _ _ ih => exact ih

def InDeclarations (q : DeclarationOwner) (file : OriginalFile) (info : Metadata)
    (header final : MainWalk.Cursor) (option : Option Source) : Prop :=
  let p := originalMain file info.stateSchema .empty {} option info
  match option with
  | none => InScan p q header final
  | some fallback => q = .main (.runtime .argument) ∨
      ∃ cursor, readArgument file.prefixBytes header.parser = some (fallback, cursor) ∧
        InScan p q (argumentCursor p header cursor) final

theorem declarations_stored {file info header arguments option final rows checks}
    (path : DeclarationPath file info.stateSchema .empty {} info header arguments option final rows checks)
    (site : q.InDeclarations file info header final option) : q.Stored final.parser := by
  cases path with
  | direct => exact InScan.stored site
  | argument read scan =>
    rcases site with rfl | ⟨_, found, rest⟩
    · apply walk_keeps scan.path
      have source := readArgument_iff.mp read
      cases source
      change (header.parser.directUses.set .argument true).get .argument = true
      rw [Names.OperationSet.get_set, ite_eq_left rfl]
    · cases Option.some.inj (read.symm.trans found)
      exact rest.stored

end DeclarationOwner
end Silver.Packages.ProtectedObjects.ReportSites
