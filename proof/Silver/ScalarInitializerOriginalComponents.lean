module

public import Silver.ScalarInitializerOriginalRows

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer

structure Component (α : Type) where
  start : Nat
  parsed : Mixed.Parsed α

def Component.term (c : Component α) := c.parsed.value.term

def componentEntries (cs : List (Component α)) : List (Occurrence.Entry ExpressionActual) :=
  cs.flatMap fun c => c.parsed.value.entries

def Component.In (span : ApplicationUnits.Span) (c : Component α) : Prop :=
  span.first < c.start ∧ c.start ≤ span.after ∧ c.parsed.after ≤ span.after

/-- The aggregate and String readers visit components in written order. Each
component has the exact term and original occurrences returned at its cursor. -/
structure ComponentsAt {file : OriginalFile} (span : ApplicationUnits.Span) (g : Mixed.Grammar file.prefixBytes α)
    (cs : List (Component α)) : Prop where
  original : ∀ c ∈ cs, c.In span ∧ g.At c.start c.parsed
  ordered : cs.Pairwise (fun c d => c.parsed.after ≤ d.start)

theorem component_tables_unique {file : OriginalFile} {caller : Caller} {embed : α → ExpressionActual}
    {cs : List (Component α)}
    (original : ∀ c ∈ cs, Mixed.Facts file caller embed c.start c.parsed)
    (ordered : cs.Pairwise (fun c d => c.parsed.after ≤ d.start)) :
    UniqueSites (componentEntries cs) := by
  induction cs with
  | nil => simp [UniqueSites, componentEntries]
  | cons c rest ih =>
    have head := original c List.mem_cons_self
    have tail := fun (d : Component α) (member : d ∈ rest) => original d (List.mem_cons_of_mem _ member)
    obtain ⟨before, later⟩ := List.pairwise_cons.mp ordered
    change (List.map _ (c.parsed.value.entries ++ componentEntries rest)).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨head.unique, ih tail later, ?_⟩
    intro first inHead other inTail equal
    obtain ⟨left, present, rfl⟩ := List.mem_map.mp inHead
    obtain ⟨right, rightPresent, rfl⟩ := List.mem_map.mp inTail
    obtain ⟨d, member, found⟩ := List.mem_flatMap.mp rightPresent
    have firstSpan := head.inside left present
    have lastSpan := (tail d member).inside right found
    have apart := Nat.sub_le_sub_right (before d member) (file.first - 1)
    have separated : left.key.site.span.after ≤ right.key.site.span.first :=
      Nat.le_trans firstSpan.2.2.2 (Nat.le_trans apart lastSpan.2.1)
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le firstSpan.2.2.1 separated) (congrArg (fun k : Site => k.span.first) equal)

structure ComponentTables {α : Type} (file : OriginalFile) (span : ApplicationUnits.Span) (caller : Caller)
    (embed : α → ExpressionActual) (cs : List (Component α)) : Prop where
  terms : ∀ c ∈ cs, (embed c.term).Readable caller
  unique : UniqueSites (componentEntries cs)
  readable : ∀ e ∈ componentEntries cs, e.Readable caller
  inside : ∀ e ∈ componentEntries cs, e.key.site.Nested (file.site span)
  lookup : ∀ c ∈ cs, ∀ k ∈ (embed c.term).calls, ∃ e ∈ c.parsed.value.entries,
    Occurrence.lookup (componentEntries cs) k = some e

theorem ComponentsAt.tables {file : OriginalFile} {span : ApplicationUnits.Span} {caller : Caller}
    {g : Mixed.Grammar file.prefixBytes α} {embed : α → ExpressionActual} {cs : List (Component α)}
    (parsed : ComponentsAt span g cs) (within : file.Contains span) (source : g.Original caller embed) :
    ComponentTables file span caller embed cs := by
  have originals (c : Component α) (member : c ∈ cs) : Mixed.Facts file caller embed c.start c.parsed := by
    obtain ⟨inside, atCursor⟩ := parsed.original c member
    exact source (Nat.le_trans within.1 (Nat.le_of_lt inside.1)) (Nat.le_trans inside.2.1 within.2.2) atCursor
  have unique := component_tables_unique originals parsed.ordered
  refine ⟨fun c m => (originals c m).term, unique, ?_, ?_, ?_⟩
  · intro e member
    obtain ⟨c, found, listed⟩ := List.mem_flatMap.mp member
    exact (originals c found).readable e listed
  · intro e member
    obtain ⟨c, found, listed⟩ := List.mem_flatMap.mp member
    have inside := (parsed.original c found).1
    exact entry_inside_declaration (originals c found) within inside.1 inside.2.2 e listed
  · intro c m k call
    obtain ⟨e, listed, same⟩ := (originals c m).calls k call
    exact ⟨e, listed, (lookup_unique_iff unique).mpr ⟨List.mem_flatMap.mpr ⟨c, m, listed⟩, same⟩⟩

def originalIntegerArray (file : OriginalFile) (span : ApplicationUnits.Span) (s : Scope) (item : ArrayBindings.Binding)
    (cs : List (Component IntegerOperand)) : Declaration :=
  ⟨file.site span, s.withEntries (componentEntries cs), .integerArray item, cs.map Component.term⟩

def originalBooleanArray (file : OriginalFile) (span : ApplicationUnits.Span) (s : Scope) (item : ArrayBindings.Binding)
    (cs : List (Component BooleanOperand)) : Declaration :=
  ⟨file.site span, s.withEntries (componentEntries cs), .booleanArray item, cs.map Component.term⟩

theorem original_integer_array_form {file : OriginalFile} {span : ApplicationUnits.Span} (s : Scope)
    {ctx : EntryContext} {before : Facts} {item : ArrayBindings.Binding} {cs : List (Component IntegerOperand)}
    (tables : ComponentTables file span (s.caller ctx before) ExpressionActual.integer cs)
    (locals : DefinitionsChecked [] s.definitions) (packages : SummaryRoutinesSafeFrom ctx.schema .empty s.packages)
    (placed : (Target.integerArray item).Placed before (cs.map Component.term)) (fresh : (Target.integerArray item).FreshArray before) :
    (originalIntegerArray file span s item cs).Form ctx before :=
  ⟨⟨locals, packages, tables.readable⟩, trivial, placed, fresh, tables.inside⟩

theorem original_boolean_array_form {file : OriginalFile} {span : ApplicationUnits.Span} (s : Scope)
    {ctx : EntryContext} {before : Facts} {item : ArrayBindings.Binding} {cs : List (Component BooleanOperand)}
    (tables : ComponentTables file span (s.caller ctx before) ExpressionActual.boolean cs)
    (locals : DefinitionsChecked [] s.definitions) (packages : SummaryRoutinesSafeFrom ctx.schema .empty s.packages)
    (placed : (Target.booleanArray item).Placed before (cs.map Component.term)) (fresh : (Target.booleanArray item).FreshArray before) :
    (originalBooleanArray file span s item cs).Form ctx before := by
  refine ⟨⟨locals, packages, tables.readable⟩, ?_, placed, fresh, tables.inside⟩
  intro t m
  obtain ⟨c, present, rfl⟩ := List.mem_map.mp m
  exact tables.terms c present

def TextTerm.integerOperands : TextTerm → List IntegerOperand
  | .literal _ | .reference _ | .argument => []
  | .image value | .characterAt _ value => [value]
  | .slice _ lower upper => [lower, upper]
  | .concatenate left right => left.integerOperands ++ right.integerOperands

/-- A resolved String/Character tree retains the ordinary String operands as
well as each parsed Integer subtree in source order. -/
structure TextReading where
  term : TextTerm
  components : List (Component IntegerOperand)
  integers : components.map Component.term = term.integerOperands

def originalText (file : OriginalFile) (span : ApplicationUnits.Span) (s : Scope) (index : Nat)
    (cell : TextCell) (reading : TextReading) : Declaration :=
  ⟨file.site span, s.withEntries (componentEntries reading.components), .text index cell, reading.term⟩

theorem original_text_form {file : OriginalFile} {span : ApplicationUnits.Span} (s : Scope)
    {ctx : EntryContext} {before : Facts} {index : Nat} (cell : TextCell) {reading : TextReading}
    (tables : ComponentTables file span (s.caller ctx before) ExpressionActual.integer reading.components)
    (locals : DefinitionsChecked [] s.definitions) (packages : SummaryRoutinesSafeFrom ctx.schema .empty s.packages)
    (placed : before.texts index = none) :
    (originalText file span s index cell reading).Form ctx before :=
  ⟨⟨locals, packages, tables.readable⟩, trivial, placed, trivial, tables.inside⟩

end Silver.ScalarFunctions.Initializers
