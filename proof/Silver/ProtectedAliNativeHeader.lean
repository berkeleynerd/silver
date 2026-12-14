module

public import Silver.ProtectedAliNativeIgnored

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

open Tag (word)

set_option maxRecDepth 8192
set_option maxHeartbeats 320000

/-- Every intermediate row of a section starts in that section. This
ensures that arbitrary interleaved notes are parsed under the correct
native rules, including after the last retained row. -/
inductive Stays (u : Job) (m : Bool) (phase : Phase) : Data → List Line → Data → Prop
  | nil {d} : d.phase = phase → Stays u m phase d [] d
  | cons {d e f w ws} : d.phase = phase → line u m d w = some (boundary e) →
      Stays u m phase e ws f → Stays u m phase d (w :: ws) f

theorem Stays.append {u m phase d e f ws xs}
    (a : Stays u m phase d ws e) (b : Stays u m phase e xs f) : Stays u m phase d (ws ++ xs) f := by
  induction a with
  | nil => exact b
  | cons h t _ ih => exact .cons h t (ih b)

theorem Stays.start {u m phase d e ws} (a : Stays u m phase d ws e) : d.phase = phase := by
  cases a <;> assumption

theorem Stays.decorate {u m phase d e ws xs} {note : Line → Prop}
    (a : Stays u m phase d ws e) (layout : Decorated note ws xs)
    (ignored : ∀ {s : Data}, s.phase = phase → ∀ row, note row → line u m s row = some (boundary s)) :
    Runs u m d xs e := by
  induction layout generalizing d with
  | nil => cases a; exact .nil
  | insert extra _ ih => exact .cons (ignored a.start _ extra) (ih a)
  | keep _ ih =>
    cases a with
    | cons _ step tail => exact .cons step (ih tail)

variable {u : Job} {m : Bool} {d : Data} {doc : Document}

def initial (bits : Cells) : Data := {bits}

def bodyData (bits : Cells) : Data := {(initial bits) with header.bodySeen := true}
def specData (m : Bool) (bits : Cells) : Data :=
  {bodyData bits with header.specSeen := !m, isSpec := !m}
def hashData (m : Bool) (bits : Cells) (doc : Document) : Data :=
  {specData m bits with header.dependency := true, header.checksum := doc.hash}
def released (m : Bool) (bits : Cells) (doc : Document) : Data :=
  {hashData m bits doc with header.release := doc.release, phase := .graph}

private theorem file_transition (u : Job) (m : Bool) (d : Data) (w : Bytes) :
    consume u m (atField d .unitRow 2) w =
      ((if matchBytes (capture w)
         (if m then word .mainFile else if d.isSpec then stem u ++ word .ads else stem u ++ word .adb)
        then some (atField d .unitRow 3) else none).bind
      (fun p => if p.data.isSpec then some {p with data.header.specSeen := true}
        else some {p with data.header.bodySeen := true})) := by rfl

private theorem dependency_transition (u : Job) (m : Bool) (d : Data) (w : Bytes) :
    consume u m (atField d .dependency 1) w =
      some {atField d .dependency 2 with selected := matchBytes (capture w) (stem u ++ word .ads)} := by rfl

private theorem body_row (sizes : Capacities u) (bits : Cells) {tail} (more : tail ≠ []) :
    line u m (initial bits)
      (word .unitRow :: ((if m then mainName else unitName u) ++ word .bodyMark) ::
        (if m then word .mainFile else stem u ++ word .adb) :: tail) = some (boundary (bodyData bits)) := by
  let name := (if m then mainName else unitName u) ++ word .bodyMark
  let file := if m then word .mainFile else stem u ++ word .adb
  have nameFits : name.length ≤ maxWord := by
    have width := sizes.unitWidth
    have fixed : mainName.length ≤ maxSourceLength := by decide
    unfold name
    rw [List.length_append, show (word .bodyMark).length = 2 by rfl, maxWord]
    split <;> omega
  have fileFits : file.length ≤ maxWord := by
    have width := sizes.stemWidth
    unfold file
    split
    · decide
    · rw [List.length_append, show (word .adb).length = 4 by rfl, maxWord]
      omega
  have start : consume u m (boundary (initial bits)) (word .unitRow) =
      some (atField (initial bits) .unitRow 1) := by rfl
  have other : (!m && matchBytes (capture name) (unitName u ++ word .specMark)) = false := by
    cases m with
    | true => rfl
    | false =>
      have different : name ≠ unitName u ++ word .specMark := by
        intro eq
        exact (show word .bodyMark ≠ word .specMark by decide) (List.append_cancel_left eq)
      rw [miss different]; rfl
  have second : consume u m (atField (initial bits) .unitRow 1) name =
      some (atField (initial bits) .unitRow 2) := by
    change (if ((!m && matchBytes (capture name) (unitName u ++ word .specMark)) && !false ||
      (!false && matchBytes (capture name) name)) then
      some (atField {(initial bits) with isSpec := !m && matchBytes (capture name) (unitName u ++ word .specMark)} .unitRow 2)
      else none) = _
    rw [other, hit nameFits]; rfl
  have third : consume u m (atField (initial bits) .unitRow 2) file =
      some (atField (bodyData bits) .unitRow 3) := by
    change ((if matchBytes (capture file) (if m then word .mainFile else stem u ++ word .adb) then
       some (atField (initial bits) .unitRow 3) else none).bind (fun p => if p.data.isSpec then
         some {p with data.header.specSeen := true} else some {p with data.header.bodySeen := true})) = _
    rw [hit fileFits]
    rfl
  change line u m _ (word .unitRow :: name :: file :: tail) = _
  simp only [line, List.foldlM_cons, start, second, third, Option.bind_eq_bind, Option.bind_some]
  exact idle (by decide) (.inr (.inr ⟨rfl, by decide, .inr more⟩))

private theorem spec_row (sizes : Capacities u) (bits : Cells) {tail} (more : tail ≠ []) :
    line u false (bodyData bits)
      (word .unitRow :: (unitName u ++ word .specMark) :: (stem u ++ word .ads) :: tail) =
      some (boundary (specData false bits)) := by
  let name := unitName u ++ word .specMark
  let file := stem u ++ word .ads
  have nameFits : name.length ≤ maxWord := by
    have width := sizes.unitWidth
    unfold name
    rw [List.length_append, show (word .specMark).length = 2 by rfl, maxWord]
    omega
  have fileFits : file.length ≤ maxWord := by
    have width := sizes.stemWidth
    unfold file
    rw [List.length_append, show (word .ads).length = 4 by rfl, maxWord]
    omega
  let mid := {bodyData bits with isSpec := true}
  have start : consume u false (boundary (bodyData bits)) (word .unitRow) =
      some (atField (bodyData bits) .unitRow 1) := by rfl
  have second : consume u false (atField (bodyData bits) .unitRow 1) name =
      some (atField mid .unitRow 2) := by
    have step (w : Bytes) : consume u false (atField (bodyData bits) .unitRow 1) w =
        (if ((true && matchBytes (capture w) (unitName u ++ word .specMark)) && true ||
            (false && matchBytes (capture w) (unitName u ++ word .bodyMark))) then
          some (atField {(bodyData bits) with isSpec := true && matchBytes (capture w) (unitName u ++ word .specMark)} .unitRow 2)
          else none) := by rfl
    have test : matchBytes (capture name) (unitName u ++ word .specMark) = true := hit nameFits
    rw [step, test]
    rfl
  have third : consume u false (atField mid .unitRow 2) file =
      some (atField (specData false bits) .unitRow 3) := by
    rw [file_transition]
    have test : (if false = true then word .mainFile else
        if mid.isSpec then stem u ++ word .ads else stem u ++ word .adb) = file := by rfl
    rw [test, hit fileFits]
    rfl
  change line u false _ (word .unitRow :: name :: file :: tail) = _
  simp only [line, List.foldlM_cons, start, second, third, Option.bind_eq_bind, Option.bind_some]
  exact idle (by decide) (.inr (.inr ⟨rfl, by decide, .inr more⟩))

private theorem dependency_row (sizes : Capacities u) (bits : Cells) (inv : Inventory u m doc) :
    line u m (specData m bits)
      [word .dependency, stem u ++ word .ads, doc.timestamp, doc.hash, unitName u ++ word .specMark] =
      some (boundary (hashData m bits doc)) := by
  let name := unitName u ++ word .specMark
  let file := stem u ++ word .ads
  have nameFits : name.length ≤ maxWord := by
    have width := sizes.unitWidth
    unfold name
    rw [List.length_append, show (word .specMark).length = 2 by rfl, maxWord]
    omega
  have fileFits : file.length ≤ maxWord := by
    have width := sizes.stemWidth
    unfold file
    rw [List.length_append, show (word .ads).length = 4 by rfl, maxWord]
    omega
  let p := fun (d : Data) n => {atField d .dependency n with selected := true}
  let start := specData m bits
  let mid := {start with header.checksum := doc.hash}
  have two : consume u m (atField start .dependency 1) file = some (p start 2) := by
    rw [dependency_transition]
    have test : matchBytes (capture file) (stem u ++ word .ads) = true := hit fileFits
    rw [test]
  have three : consume u m (p start 2) doc.timestamp = some (p start 3) := by rfl
  have four : consume u m (p start 3) doc.hash = some (p mid 4) := by
    change ((if (!(capture doc.hash).long && decide ((capture doc.hash).data.length = 8) &&
      (chars (capture doc.hash)).all hexadecimal) then some (p start 4) else none).bind
        fun s => some {s with data.header.checksum := (chars (capture doc.hash)).take 8}) = _
    have fits : doc.hash.length ≤ maxWord := by rw [inv.eight]; decide
    rw [chars_capture fits, captured fits, List.length_map,
      List.take_of_length_le (Nat.le_of_eq inv.eight), inv.eight, List.all_eq_true.mpr inv.hex]
    rfl
  have five : consume u m (p mid 4) name = some (p (hashData m bits doc) 5) := by
    have step (w : Bytes) : consume u m (p mid 4) w =
        ((if true && matchBytes (capture w) (unitName u ++ word .specMark)
          then some (p mid 5) else none).bind
          fun s => some {s with data.header.dependency := true}) := by rfl
    have test : matchBytes (capture name) (unitName u ++ word .specMark) = true := hit nameFits
    rw [step, test]
    rfl
  have one : consume u m (boundary start) (word .dependency) = some (atField start .dependency 1) := by rfl
  change line u m start [word .dependency, file, doc.timestamp, doc.hash, name] = _
  simp only [line, List.foldlM_cons, one, two, three, four, five, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem header_stays (sizes : Capacities u) (bits : Cells) (inv : Inventory u m doc) :
    Stays u m .header (initial bits) (headerRows u m doc) (hashData m bits doc) := by
  have dep := dependency_row sizes bits inv
  have body := body_row (m := m) sizes bits inv.bodyFields
  cases m
  · exact .cons rfl body (.cons rfl (spec_row sizes bits (inv.specFields rfl)) (.cons rfl dep (.nil rfl)))
  · exact .cons rfl body (.cons rfl dep (.nil rfl))

private theorem release_pass (version : Compatible doc.release) (e : Input)
    (item : e.item = capture doc.release) (p : Parser) : releaseTest.run e p = true := by
  have ok := (supported_iff doc.release).mpr version
  have short : (capture doc.release).long = false := by rw [captured version.width]
  change (!e.item.long && (VersionCheck.test (chars e.item) .nonempty &&
    (VersionCheck.test (chars e.item) .family && (VersionCheck.test (chars e.item) .canonical &&
      (VersionCheck.test (chars e.item) .digits && true))))) = true
  rw [item, short, chars_capture version.width]
  unfold supported at ok
  simp only [versionChecks, List.all_cons, List.all_nil, VersionCheck.test, version.width, decide_true] at ok
  exact ok

theorem version_row (bits : Cells) (version : Compatible doc.release) :
    line u m (hashData m bits doc) (versionRow doc.release) = some (boundary (released m bits doc)) := by
  let d := hashData m bits doc
  let q := {atField d .version 4 with data.header.release := doc.release}
  have one : consume u m (boundary d) (word .version) = some (atField d .version 1) := by rfl
  have two : consume u m (atField d .version 1) (word .spark) = some (atField d .version 2) := by rfl
  have three : consume u m (atField d .version 2) (word .fsf) = some (atField d .version 3) := by rfl
  have four : consume u m (atField d .version 3) doc.release = some q := by
    change ((if releaseTest.run ⟨u, m, capture doc.release⟩ (atField d .version 4) then
      some (atField d .version 4) else none).bind
        fun s => some {s with data.header.release := chars (capture doc.release)}) = _
    rw [release_pass version _ rfl, chars_capture version.width]
    rfl
  change line u m d _ = _
  simp only [line, versionRow, List.foldlM_cons, one, two, three, four, Option.bind_eq_bind,
    Option.bind_some]
  rfl

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
