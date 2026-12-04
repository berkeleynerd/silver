module

public import Silver.ScalarCallOccurrence

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open ApplicationUnits

/-- Package readers see the pool up to the current unit's end. A single-file
Main uses its own bytes directly. The source identity records the original unit. -/
inductive OriginalFile
  | single (bytes : Source)
  | packed (bundle : Bundle) (kind : UnitKind)

def OriginalFile.source : OriginalFile → Source
  | .single bytes => bytes
  | .packed bundle kind => bundle.unitSource kind

def OriginalFile.prefixBytes : OriginalFile → Source
  | .single bytes => bytes
  | .packed bundle kind => bundle.prefix kind

def OriginalFile.kind : OriginalFile → UnitKind
  | .single _ => .mainBody
  | .packed _ unit => unit

def OriginalFile.first : OriginalFile → Nat
  | .single _ => 1
  | .packed bundle unit => (bundle.units unit).first

def OriginalFile.Valid : OriginalFile → Prop
  | .single _ => True
  | .packed bundle _ => bundle.Valid

def OriginalFile.site (file : OriginalFile) (span : Span) : Site :=
  let offset := file.first - 1
  ⟨file.kind, ⟨span.first - offset, span.after - offset⟩⟩

theorem OriginalFile.packed_site (bundle : Bundle) (kind : UnitKind) (span : Span) :
    (packed bundle kind).site span = Site.fromPool kind bundle span := rfl

def OriginalFile.Contains (file : OriginalFile) (span : Span) : Prop :=
  file.first ≤ span.first ∧ span.first < span.after ∧ span.after ≤ file.prefixBytes.length + 1

theorem OriginalFile.first_pos {file : OriginalFile} (valid : file.Valid) : 0 < file.first := by
  cases file with
  | single => exact Nat.zero_lt_one
  | packed bundle kind => exact (bundle.span_bounds valid kind).1

theorem OriginalFile.source_eq {file : OriginalFile} (valid : file.Valid) :
    file.source = file.prefixBytes.drop (file.first - 1) := by
  cases file with
  | single => rfl
  | packed bundle kind => exact bundle.unitSource_eq_prefix_drop valid kind

theorem OriginalFile.site_bounds {file : OriginalFile} {span : Span} (valid : file.Valid) (inside : file.Contains span) :
    0 < (file.site span).span.first ∧ (file.site span).span.first < (file.site span).span.after ∧
      (file.site span).span.after ≤ file.source.length + 1 := by
  obtain ⟨first, progress, endBound⟩ := inside
  have positive := file.first_pos valid
  simp only [site, source_eq valid, List.length_drop]
  omega

theorem OriginalFile.site_width {file : OriginalFile} {span : Span} (inside : file.Contains span) :
    (file.site span).width = span.after - span.first := by
  obtain ⟨first, progress, _⟩ := inside
  simp only [site, Site.width]
  omega

theorem OriginalFile.site_injective {file : OriginalFile} {left right : Span}
    (leftInside : file.Contains left) (rightInside : file.Contains right) (same : file.site left = file.site right) :
    left = right := by
  have first := congrArg (fun (s : Site) => s.span.first) same
  have after := congrArg (fun (s : Site) => s.span.after) same
  simp only [site] at first after
  obtain ⟨l, lo, _⟩ := leftInside
  obtain ⟨r, ro, _⟩ := rightInside
  cases left
  cases right
  congr 1 <;> dsimp only at * <;> omega

theorem OriginalFile.site_nested {file : OriginalFile} {outer inner : Span} (within : file.Contains outer)
    (starts : outer.first < inner.first) (progress : inner.first < inner.after) (ends : inner.after ≤ outer.after) :
    (file.site inner).Nested (file.site outer) := by
  obtain ⟨lower, _, _⟩ := within
  simp only [site, Site.Nested, true_and]
  omega

/-- Both coordinates select the same original bytes, including interior
trivia. The span can end at the boundary of the selected original unit. -/
theorem OriginalFile.slice_eq {file : OriginalFile} {span : Span} (valid : file.Valid) (inside : file.Contains span) :
    (file.source.drop ((file.site span).span.first - 1)).take (file.site span).width =
      (file.prefixBytes.drop (span.first - 1)).take (span.after - span.first) := by
  rw [source_eq valid, site_width inside, List.drop_drop]
  have lower := inside.1
  have positive := file.first_pos valid
  congr 2
  simp only [site]
  omega

end Silver.ScalarFunctions.Occurrence
