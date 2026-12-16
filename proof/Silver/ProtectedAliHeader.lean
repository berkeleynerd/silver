module

public import Silver.ProtectedAliFormat

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
open Driver (Job)
open Tag (word)

/-! Consume_Word and End_Line on the producer layout. Discarded header
records and Other GG records have no persistent effect. Field numbers
saturate strictly after 5, the last field compared by index. All data after
the third unit field is ignored except for the test that one field follows. -/

def visible (unit : Job) : Line → Bool
  | [] => false
  | tag :: tail =>
    if tag = word .dependency then decide (tail.head? = some (stem unit ++ word .ads))
    else if tag = word .graph then
      match tail with
      | [] => false
      | what :: _ => decide (what ∈ [word .direct, word .locking, word .singleton, word .finish])
    else decide (tag = word .unitRow ∨ tag = word .version)

variable {unit : Job} {main : Bool} {doc : Document}

private theorem Decorated.erase {other : Line → Prop} {core physical : List Line}
    (d : Decorated other core physical) (ignored : ∀ row, other row → visible unit row = false) :
    physical.filter (visible unit) = core.filter (visible unit) := by
  induction d with
  | nil => rfl
  | insert note _ ih => rw [List.filter_cons, ignored _ note]; exact ih
  | keep _ ih => rw [List.filter_cons, List.filter_cons, ih]

private theorem headerNote_ignored (row) (note : HeaderNote unit row) : visible unit row = false := by
  cases note with
  | blank => rfl
  | dependency different => simp [visible, different]
  | «opaque» other =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    simp [visible, other.1, other.2.1, other.2.2.1, other.2.2.2]

private theorem graphNote_ignored (row) (note : GraphNote row) : visible unit row = false := by
  cases note with
  | blank => rfl
  | «opaque» other =>
    simp only [visible, show word .graph ≠ word .dependency by decide, ↓reduceIte, other, decide_false]

private theorem header_visible (unit : Job) (main : Bool) (doc : Document) :
    (headerRows unit main doc).filter (visible unit) = headerRows unit main doc := by
  cases main <;>
    simp [headerRows, visible, show word .unitRow ≠ word .dependency by decide,
      show word .unitRow ≠ word .graph by decide]

private theorem graph_visible (unit : Job) (doc : Document) :
    (graphRows unit doc).filter (visible unit) = graphRows unit doc := by
  have yes (g : Group) :
      (groupRows unit g).filter (visible unit) = groupRows unit g := by
    unfold groupRows
    cases g.locking <;>
      simp [directRow, lockRow, visible, show word .graph ≠ word .dependency by decide]
  have groups (gs : List Group) :
      (gs.flatMap (groupRows unit)).filter (visible unit) = gs.flatMap (groupRows unit) := by
    induction gs with
    | nil => rfl
    | cons g rest ih => rw [List.flatMap_cons, List.filter_append, yes, ih]
  unfold graphRows
  rw [List.filter_append, groups]
  cases registered doc <;>
    simp [instanceRow, visible, show word .graph ≠ word .dependency by decide]

/-- Pointwise equal bytes including simultaneous EOF imply the two opened
files compare equal. Every byte is nonzero. Only absolute D paths allow high bytes.
The I/O premise supplies both zero error indicators and both zero close
results. No matching file or EOF flag is supplied by the parser. -/
def input (unit : Job) (final phaseOne : Bytes) : Option (List Line) :=
  if final = phaseOne ∧ final.all octet = true ∧ (lex final).all supportedBytes = true then
    some ((lex final).filter (visible unit)) else none

theorem Emitted.input {final phaseOne} (printed : Emitted unit main doc final phaseOne) :
    Ali.input unit final phaseOne =
      some (headerRows unit main doc ++ (versionRow doc.release :: (graphRows unit doc ++ [endMarker]))) := by
  obtain ⟨h, g, hn, gn, layout⟩ := printed.output
  have version : visible unit (versionRow doc.release) = true := by
    simp [visible, versionRow, show word .version ≠ word .dependency by decide,
      show word .version ≠ word .graph by decide]
  have marker : visible unit endMarker = true := by
    simp [visible, endMarker, show word .graph ≠ word .dependency by decide]
  have chars : (lex final).all supportedBytes = true := by
    rw [layout.lex]
    exact List.all_eq_true.mpr layout.characters
  rw [Ali.input, ite_eq_left ⟨printed.identical, List.all_eq_true.mpr layout.standard, chars⟩]
  simp only [layout.lex, List.filter_append,
    hn.erase headerNote_ignored, gn.erase graphNote_ignored, header_visible, graph_visible,
    List.filter_cons, version, marker, List.filter_nil, List.append_assoc, List.cons_append, List.nil_append, ↓reduceIte]

def matchesWord (item value : Bytes) : Bool := decide (item.length ≤ maxWord ∧ item = value)

theorem matches_self {w : Bytes} (short : w.length ≤ maxWord) : matchesWord w w = true :=
  decide_eq_true ⟨short, rfl⟩

structure Header where
  bodySeen : Bool
  specSeen : Bool
  dependency : Bool
  checksum : Bytes
  release : Bytes

def unitRow (expected file : Bytes) : Line → Bool
  | tag :: name :: source :: (_ :: _) =>
    decide (tag = word .unitRow) && matchesWord name expected && matchesWord source file
  | _ => false

inductive VersionCheck | fits | nonempty | family | canonical | digits

def versionChecks : List VersionCheck := [.fits, .nonempty, .family, .canonical, .digits]

def VersionCheck.test (release : Bytes) : VersionCheck → Bool
  | .fits => decide (release.length ≤ maxWord)
  | .nonempty => decide ((word .family).length + 1 ≤ release.length)
  | .family => decide (release.take (word .family).length = word .family)
  | .canonical => decide (release.length = (word .family).length + 1 ∨
      (release.drop (word .family).length).head? ≠ some '0')
  | .digits => (release.drop (word .family).length).all isDigit

def supported (release : Bytes) : Bool := versionChecks.all (VersionCheck.test release)

theorem supported_iff (release : Bytes) : supported release = true ↔ Compatible release := by
  simp only [supported, versionChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    VersionCheck.test, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨width, nonempty, family, first, digits⟩
    have spelled := List.take_append_drop (word .family).length release
    rw [family] at spelled
    refine ⟨width, release.drop (word .family).length, spelled.symm, ?_, ?_, digits⟩
    · rw [← List.length_pos_iff, List.length_drop]
      omega
    · intro several
      rw [List.length_drop] at several
      exact first.resolve_left (by omega)
  · rintro ⟨width, suffix, rfl, nonempty, first, digits⟩
    have positive := List.length_pos_iff.mpr nonempty
    rw [List.take_left, List.drop_left]
    refine ⟨width, ?_, rfl, ?_, digits⟩
    · rw [List.length_append]
      omega
    · by_cases h : 1 < suffix.length
      · exact Or.inr (first h)
      · rw [List.length_append]
        exact Or.inl (by omega)

def dependency (unit : Job) (body spec : Bool) : List Line → Option (Header × List Line)
  | [tag, file, _, hash, name] :: [qq, spark, vendor, release] :: rest =>
    if qq = word .version ∧ spark = word .spark ∧ vendor = word .fsf ∧ supported release then
      let dep := decide (tag = word .dependency) && matchesWord file (stem unit ++ word .ads) &&
        decide (hash.length = 8) && hash.all hexadecimal &&
        matchesWord name (unitName unit ++ word .specMark)
      some (⟨body, spec, dep, hash, release⟩, rest)
    else none
  | _ => none

/-- In producer order U records precede the selected D record and the QQ
delimiter. Header cardinalities are thus checked by the list patterns,
including absence of a second selected dependency or unit. -/
def readHeader (unit : Job) (main : Bool) : List Line → Option (Header × List Line)
  | body :: rest =>
    if main then dependency unit (unitRow (mainName ++ word .bodyMark) (word .mainFile) body) false rest
    else match rest with
      | spec :: rows =>
        dependency unit (unitRow (unitName unit ++ word .bodyMark) (stem unit ++ word .adb) body)
          (unitRow (unitName unit ++ word .specMark) (stem unit ++ word .ads) spec) rows
      | [] => none
  | [] => none

private theorem unitRow_exact {name file tail}
    (nameFits : name.length ≤ maxWord) (fileFits : file.length ≤ maxWord) (fields : tail ≠ []) :
    unitRow name file (word .unitRow :: name :: file :: tail) = true := by
  cases tail with
  | nil => exact (fields rfl).elim
  | cons => simp only [unitRow, decide_true, matches_self nameFits, matches_self fileFits, Bool.and_self]

/-- The unit and dependency rows are independent of the graph which
follows them. Both the finite and the persistent reader use this layout. -/
structure HeaderFields (main : Bool) (doc : Document) : Prop where
  eight : doc.hash.length = 8
  hex : ∀ c ∈ doc.hash, hexadecimal c = true
  bodyFields : doc.bodyTail ≠ []
  specFields : main = false → doc.specTail ≠ []

theorem HeaderFields.header (written : HeaderFields main doc) (version : Compatible doc.release)
    (names : Capacities unit) (rest : List Line) :
    readHeader unit main (headerRows unit main doc ++ versionRow doc.release :: rest) =
      some (⟨true, !main, true, doc.hash, doc.release⟩, rest) := by
  have u := names.unitWidth
  have s := names.stemWidth
  have n1 : (unitName unit ++ word .bodyMark).length ≤ maxWord := by
    rw [List.length_append, show (word .bodyMark).length = 2 by rfl, maxWord]; omega
  have n2 : (unitName unit ++ word .specMark).length ≤ maxWord := by
    rw [List.length_append, show (word .specMark).length = 2 by rfl, maxWord]; omega
  have f1 : (stem unit ++ word .adb).length ≤ maxWord := by
    rw [List.length_append, show (word .adb).length = 4 by rfl, maxWord]; omega
  have f2 : (stem unit ++ word .ads).length ≤ maxWord := by
    rw [List.length_append, show (word .ads).length = 4 by rfl, maxWord]; omega
  have body := written.bodyFields
  have hex := List.all_eq_true.mpr written.hex
  have eight := written.eight
  have supportedVersion := (supported_iff doc.release).mpr version
  cases main with
  | false =>
    simp only [headerRows, versionRow, supportedVersion, and_self, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, readHeader, unitRow_exact n1 f1 body,
      unitRow_exact n2 f2 (written.specFields rfl), dependency, decide_true, matches_self f2,
      eight, hex, matches_self n2, Bool.and_self, Bool.not_false]
  | true =>
    have mainNameFits : (mainName ++ word .bodyMark).length ≤ maxWord := by decide
    have mainFileFits : (word .mainFile).length ≤ maxWord := by decide
    simp only [headerRows, versionRow, supportedVersion, and_self, ↓reduceIte, List.cons_append, List.nil_append,
      readHeader, unitRow_exact mainNameFits mainFileFits body, dependency, decide_true,
      matches_self f2, eight, hex, matches_self n2, Bool.and_self, Bool.not_true]

theorem Inventory.header (written : Inventory unit main doc) (version : Compatible doc.release)
    (names : Capacities unit) (rest : List Line) :
    readHeader unit main (headerRows unit main doc ++ versionRow doc.release :: rest) =
      some (⟨true, !main, true, doc.hash, doc.release⟩, rest) :=
  HeaderFields.header ⟨written.eight, written.hex, written.bodyFields, written.specFields⟩
    version names rest

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
