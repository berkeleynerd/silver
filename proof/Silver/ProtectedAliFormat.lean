module

public import Silver.ProtectedAliProducer

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
open Packages.ProtectedObjects.Locking
open Driver (Job)

/-- Literals used by both the interpretation and the Ada rendering. -/
inductive Tag
  | unitRow | dependency | version | graph | direct | locking | singleton | finish
  | spark | fsf | family | defaultPriority | specMark | bodyMark | ads | adb | mainFile

def Tag.word : Tag → Bytes
  | .unitRow => driver_chars% "U"
  | .dependency => driver_chars% "D"
  | .version => driver_chars% "QQ"
  | .graph => driver_chars% "GG"
  | .direct => driver_chars% "EK_DIRECT_CALLS"
  | .locking => driver_chars% "EK_LOCKING_CALL"
  | .singleton => driver_chars% "EK_PROTECTED_INSTANCE"
  | .finish => driver_chars% "EK_END_MARKER"
  | .spark => driver_chars% "SPARKVERSION"
  | .fsf => driver_chars% "FSF"
  | .family => driver_chars% "16.1."
  | .defaultPriority => driver_chars% "DEFAULT_PRIO"
  | .specMark => driver_chars% "%s"
  | .bodyMark => driver_chars% "%b"
  | .ads => driver_chars% ".ads"
  | .adb => driver_chars% ".adb"
  | .mainFile => driver_chars% "main.adb"

open Tag (word)

/-- The producer spells a canonical decimal patch in the selected family.
Only the width of the full word is bounded. -/
structure Compatible (release : Bytes) : Prop where
  width : release.length ≤ maxWord
  patch : ∃ suffix : Bytes, release = word .family ++ suffix ∧ suffix ≠ [] ∧
    (1 < suffix.length → suffix.head? ≠ some '0') ∧ ∀ c ∈ suffix, isDigit c = true

def versionRow (release : Bytes) : Line := [word .version, word .spark, word .fsf, release]
def endMarker : Line := [word .graph, word .finish]

def headerRows (unit : Job) (main : Bool) (doc : Document) : List Line :=
  let bodyName := (if main then mainName else unitName unit) ++ word .bodyMark
  let file := if main then word .mainFile else stem unit ++ word .adb
  let specName := unitName unit ++ word .specMark
  let spec := stem unit ++ word .ads
  [word .unitRow :: bodyName :: file :: doc.bodyTail] ++
    (if main then [] else [word .unitRow :: specName :: spec :: doc.specTail]) ++
    [[word .dependency, spec, doc.timestamp, doc.hash, specName]]

def directRow (unit : Job) (g : Group) : Line :=
  word .graph :: word .direct :: externalName unit g.owner :: g.count ::
    g.targets.map (externalName unit)

def lockRow (unit : Job) (owner : Symbol) (id : Nat) : Line :=
  [word .graph, word .locking, externalName unit owner, objectName unit,
    externalName unit (.caller (.routine id))]

def groupRows (unit : Job) (g : Group) : List Line :=
  directRow unit g :: (g.locking.toList.map (lockRow unit g.owner))

def instanceRow (unit : Job) : Line :=
  [word .graph, word .singleton, objectName unit, word .defaultPriority]

def registered (doc : Document) := doc.groups.any fun g => g.locking.isSome

def graphRows (unit : Job) (doc : Document) : List Line :=
  doc.groups.flatMap (groupRows unit) ++ if registered doc then [instanceRow unit] else []

/-- Unrelated data has no cardinality bound. Dependencies on other files
and GG entries for other analyses retain all their original words. -/
inductive HeaderNote (unit : Job) : Line → Prop
  | blank : HeaderNote unit []
  | dependency {file rest} : file ≠ stem unit ++ word .ads →
      HeaderNote unit (word .dependency :: file :: rest)
  | opaque {tag rest} : tag ∉ [word .unitRow, word .dependency, word .version, word .graph] →
      HeaderNote unit (tag :: rest)

inductive GraphNote : Line → Prop
  | blank : GraphNote []
  | opaque {tag rest} : tag ∉ [word .direct, word .locking, word .singleton, word .finish] →
      GraphNote (word .graph :: tag :: rest)

inductive Decorated (note : Line → Prop) : List Line → List Line → Prop
  | nil : Decorated note [] []
  | insert {l xs ys} : note l → Decorated note xs ys → Decorated note xs (l :: ys)
  | keep {l xs ys} : Decorated note xs ys → Decorated note (l :: xs) (l :: ys)

/-- One indexed unit in the pinned producer's ALI format. This describes
the physical rows of its two files, independently of any parser state. -/
structure Emitted (unit : Job) (main : Bool) (doc : Document) (final phaseOne : Bytes) : Prop where
  inventory : Inventory unit main doc
  version : Compatible doc.release
  identical : final = phaseOne
  output : ∃ header graph,
    Decorated (HeaderNote unit) (headerRows unit main doc) header ∧
    Decorated GraphNote (graphRows unit doc) graph ∧
    Layout final (header ++ [versionRow doc.release] ++ graph ++ [endMarker])

structure Format (unit : Job) (files : Files) (exports : Exports) : Prop where
  names : Identities unit
  main : Emitted unit true exports.main files.main files.mainPhaseOne
  packageUnit : Emitted unit false exports.packageUnit files.packageFinal files.packagePhaseOne
  sameVersion : exports.main.release = exports.packageUnit.release

variable {unit : Job} {files : Files} {exports : Exports}

theorem Format.registered (fmt : Format unit files exports) {g} (member : g ∈ exports.groups) :
    Registered unit g := by
  rcases List.mem_append.mp member with h | h
  · exact (fmt.main.inventory.rows _ h).locking
  · exact (fmt.packageUnit.inventory.rows _ h).locking

theorem Format.representative (fmt : Format unit files exports) (caller : Caller)
    (locked : exports.receipt.locks caller = true) :
    ∃ id, exports.lockTarget caller id = true ∧ holds unit.analysis.packageInfo (.routine id) = true := by
  obtain ⟨g, member, owner, found⟩ := (exports.lock_iff caller).mp locked
  obtain ⟨id, present⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨_, _, action⟩ := (fmt.registered member).represents id present
  exact ⟨id, (exports.lockTarget_iff caller id).mpr ⟨g, member, owner, present⟩, action⟩

theorem Format.locked (fmt : Format unit files exports) (caller : Caller) (id : Nat)
    (called : exports.receipt.calls caller id = true)
    (action : holds unit.analysis.packageInfo (.routine id) = true) :
    exports.receipt.locks caller = true := by
  obtain ⟨g, member, owner, target⟩ := (exports.call_iff caller id).mp called
  exact (exports.lock_iff caller).mpr ⟨g, member, owner, (fmt.registered member).covers id target action⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
