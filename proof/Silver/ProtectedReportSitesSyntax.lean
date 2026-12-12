module

public import Silver.ProtectedEdgeAcquisition

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ReportSites
open Compose Predicate ApplicationPackages PackageBindings ScalarReadEffects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Initializers ControlBlocks

set_option maxRecDepth 4096

/-- Package routine numbers are one-based. Runtime identities have the
operation selected at the call site, independent of the caller's summary. -/
inductive Target
  | routine (id : Nat)
  | runtime (op : Names.Operation)

namespace Target

def Operand (term : ExpressionActual) (entries : List (Entry ExpressionActual)) : Target → Prop
  | .runtime op => op = .validity ∧ ReadEffects.queries term entries = true
  | .routine id => 0 < id ∧ id ≤ maxRoutines ∧
    ((∃ key ∈ term.calls, key.callee = .packageFunction id) ∨
      ∃ e ∈ entries, ∃ arg ∈ e.written, ∃ key ∈ arg.2.value.calls, key.callee = .packageFunction id)

def Expression (x : Target) (e : ReadExpression) : Prop := x.Operand e.term e.nested

def TextOperand (v : Mixed.Parsed TextReading) : Target → Prop
  | .runtime op => op = .validity ∧ v.value.entries.any ReadEffects.argumentQueries = true
  | .routine id => 0 < id ∧ id ≤ maxRoutines ∧
    ((∃ key ∈ v.value.term.term.calls, key.callee = .packageFunction id) ∨
      ∃ e ∈ v.value.entries, ∃ arg ∈ e.written, ∃ key ∈ arg.2.value.calls, key.callee = .packageFunction id)

def Index (x : Target) : TextAssignment.Form → Prop
  | .element i => x.Operand (.integer i.term) i.parsed.value.entries
  | _ => False

def Basic (x : Target) : Statements.Statement → Prop
  | .null => False
  | .reject => x = .runtime .reject
  | .assignment _ rhs => x.Expression rhs.expression
  | .arrayAssignment p => x.Expression p.subscript.value ∨ x.Expression p.value.value
  | .textAssignment p => x.Index p.form ∨ x.TextOperand p.value
  | .output p => x = .runtime p.op.operation ∨ x.TextOperand p.operand

def Arguments (x : Target) (p : ProcedureCall.Payload) : Prop :=
  ∃ first a, ProcedureCall.Argument.expression first a ∈ p.inputs ∧ x.Expression a.value

def Procedure (x : Target) : ProcedureCall.Statement → Prop
  | .libraryCall id p _ => x.Arguments p ∨ x = .routine id
  | .localCall _ p => x.Arguments p

def Condition (x : Target) (arm : Control.Arm) : Prop :=
  x.Operand (.boolean arm.condition.original.value.term) arm.condition.original.value.entries

def Bound (x : Target) (v : CheckedInteger) : Prop :=
  x.Operand (.integer v.original.value.term) v.original.value.entries

def Header (x : Target) : Loops.Header → Prop
  | .counted _ lower upper => x.Bound lower ∨ x.Bound upper
  | .range .. | .array .. => False

/-- No path predicate or execution enters this traversal. It examines both
conditional arms, both loop bounds and the entire body and continuation. -/
def InBlock (x : Target) : Block → Prop
  | .empty => False
  | .basic item rest => x.Basic item ∨ x.InBlock rest
  | .procedure call rest => x.Procedure call ∨ x.InBlock rest
  | .conditional arm yes no rest =>
    x.Condition arm ∨ x.InBlock yes ∨ x.InBlock no ∨ x.InBlock rest
  | .iteration _ _ header body rest => x.Header header ∨ x.InBlock body ∨ x.InBlock rest

theorem no_argument (code : Block) : ¬ InBlock (.runtime .argument) code := by
  induction code with
  | empty => exact fun h => h
  | basic item _ tail =>
    cases item with
    | textAssignment p =>
      cases shape : p.form <;> simp [InBlock, Basic, Index, shape, TextOperand, tail, Operand]
    | output p => cases kind : p.op <;> simp [InBlock, Basic, kind, OutputStatement.Op.operation, TextOperand, tail]
    | _ => simp [InBlock, Basic, Expression, Operand, tail]
  | procedure call _ tail =>
    cases call <;> simp [InBlock, Procedure, Arguments, Expression, Operand, tail]
  | conditional _ _ _ _ yes no tail =>
    simp [InBlock, Condition, Operand, yes, no, tail]
  | iteration _ _ header _ _ body tail =>
    cases header <;> simp [InBlock, Header, Bound, Operand, body, tail]

def ReadBy (queries : Bool) (bits : RoutineSet) : Target → Prop
  | .runtime op => op = .validity ∧ queries = true
  | .routine id => Locking.HasCallee bits id

def Explicit (uses : Names.OperationSet) : Target → Prop
  | .runtime op => uses.get op = true
  | .routine _ => False

def Recorded (x : Target) (d : DirectFields) : Prop :=
  x.Explicit d.uses ∨ x.ReadBy d.queries d.callees

def Transfer (x : Target) (a b : DirectFields) (site : Prop) : Prop :=
  a.callees.length = maxRoutines → b.callees.length = maxRoutines ∧
    (x.Recorded a ∨ site → x.Recorded b)

variable {x : Target} {a b c : DirectFields} {P Q : Prop}

theorem operand_read {term entries} (site : x.Operand term entries) (ctx : ReadEffects.Context) :
    let read := ReadEffects.complete ctx term entries
    x.ReadBy read.queriesValidity read.directCallees := by
  cases x with
  | runtime op => exact ⟨site.1, (ReadEffects.complete_queries ..).trans site.2⟩
  | routine id =>
    exact ⟨site.1, site.2.1, (ReadEffects.complete_direct_callees id site.1 site.2.1 ctx _ _).mpr site.2.2⟩

theorem source_read {term entries} (site : x.Operand term entries) (ctx : ReadEffects.Context) :
    x.ReadBy (ReadEffects.queries term entries) (ReadEffects.directCallees term entries) := by
  rw [← ReadEffects.complete_queries ctx, ← ReadEffects.complete_callees ctx]
  exact operand_read site ctx

theorem union_get (l r : RoutineSet) (id : Nat) (pos : 0 < id) (bound : id ≤ maxRoutines) :
    RoutineSet.get (unionCallees l r) id = (RoutineSet.get l id || RoutineSet.get r id) := by
  have inside : id - 1 < maxRoutines := by omega
  simp [unionCallees, RoutineSet.get, List.getD_eq_getElem?_getD, inside]

theorem ReadBy.union {ql qr l r} (site : x.ReadBy ql l ∨ x.ReadBy qr r) :
    x.ReadBy (ql || qr) (unionCallees l r) := by
  cases x with
  | runtime op =>
    rcases site with h | h
    · exact ⟨h.1, Bool.or_eq_true_iff.mpr (.inl h.2)⟩
    · exact ⟨h.1, Bool.or_eq_true_iff.mpr (.inr h.2)⟩
  | routine id =>
    rcases site with h | h
    · exact ⟨h.1, h.2.1, by rw [union_get _ _ id h.1 h.2.1, h.2.2, Bool.true_or]⟩
    · exact ⟨h.1, h.2.1, by rw [union_get _ _ id h.1 h.2.1, h.2.2, Bool.or_true]⟩

/-- A text expression can contain Integer calls, including their nested
Boolean actuals. Reduce its projected call bits to the text-comparison
operand lemma by duplicating its identical read set. -/
theorem text_read {v} (site : x.TextOperand v) (ctx : ReadEffects.Context) :
    let read := OutputStatement.textReads ctx v
    x.ReadBy read.queriesValidity read.directCallees := by
  cases x with
  | runtime op =>
    refine ⟨site.1, ?_⟩
    simpa only [OutputStatement.textReads, unionReads, ReadEffects.text_queries, Bool.false_or,
      ReadEffects.collect_queries, List.any_map, Function.comp_def, ReadEffects.arguments_queries] using site.2
  | routine id =>
    let term := v.value.term.term
    let relation : TextRelation := ⟨.string false, fun _ => none, term, term⟩
    let e := ExpressionActual.boolean (.textCompare relation)
    have found : Operand e v.value.entries (.routine id) := by
      refine ⟨site.1, site.2.1, ?_⟩
      rcases site.2.2 with ⟨key, member, eq⟩ | nested
      · exact .inl ⟨key, List.mem_append_left _ member, eq⟩
      · exact .inr nested
    have present := (ReadEffects.complete_direct_callees id site.1 site.2.1 ctx e v.value.entries).mpr found.2.2
    refine ⟨site.1, site.2.1, ?_⟩
    simpa only [ReadEffects.complete, ReadEffects.actual, ReadEffects.boolean, e, relation, term,
      unionReads_callee_bit _ _ id site.1 site.2.1, Bool.or_self, OutputStatement.textReads] using present

theorem Transfer.same (x : Target) (a : DirectFields) : x.Transfer a a False :=
  fun width => ⟨width, fun h => h.resolve_right id⟩

theorem Transfer.sequence (first : x.Transfer a b P) (next : x.Transfer b c Q) :
    x.Transfer a c (P ∨ Q) := by
  intro width
  obtain ⟨middle, earlier⟩ := first width
  obtain ⟨last, later⟩ := next middle
  exact ⟨last, fun h => later ((or_assoc).mpr h |>.imp_left earlier)⟩

theorem Transfer.read (a : DirectFields) (e : ReadEffect)
    (site : P → x.ReadBy e.queriesValidity e.directCallees) :
    x.Transfer a (a.withReads e) P := by
  intro _
  refine ⟨Locking.union_width .., ?_⟩
  rintro ((used | queried) | written)
  · exact .inl used
  · exact .inr (ReadBy.union (.inl queried))
  · exact .inr (ReadBy.union (.inr (site written)))

theorem Transfer.operation (x : Target) (a : DirectFields) (op : Names.Operation) :
    x.Transfer a {a with uses := a.uses.set op true} (x = .runtime op) := by
  intro width
  refine ⟨width, ?_⟩
  rintro ((used | queried) | rfl)
  · cases x with
    | routine => exact used.elim
    | runtime actual =>
      change (a.uses.set op true).get actual = true
        ∨ ReadBy a.queries a.callees (.runtime actual)
      exact .inl (by rw [Names.OperationSet.get_set]; split; exact rfl; exact used)
  · exact .inr queried
  · exact .inl (by change (a.uses.set op true).get op = true; rw [Names.OperationSet.get_set, ite_eq_left rfl])

end Target
end Silver.Packages.ProtectedObjects.ReportSites
