import Silver.Bridge
import Silver.ScalarInitializerSingleArgumentTokens

namespace Silver.Dispatch713
open Compose Gaps ScalarFunctions ScalarFunctions.Initializers
open ScalarFunctions.Occurrence.Mixed MainWalk Walk705 Entry705

theorem componentAccepted {t s d ready} {grammar : Grammar t α} {check : Initializers.Component α → Option β} {value}
    (read : readArrayComponents t s d ready grammar check = some value) : ready = true := by
  unfold readArrayComponents at read
  split at read
  · assumption
  · cases read

/-- Both aggregate component kinds use the same name and array-type guards. -/
theorem arrayGuards {file arguments state before ctx scope integers booleans read}
    (source : readArrayDeclaration file arguments state before ctx scope integers booleans = some read) :
    let t := file.prefixBytes
    let d := arrayDeclarationParts t state
    newNameAllowed t state d.first d.after arguments = true ∧
      ¬ (d.arrayAfter = 0 ∧ d.typeId = 0) := by
  dsimp only [readArrayDeclaration] at source
  split at source
  all_goals
    obtain ⟨_, values, _⟩ := Option.map_eq_some_iff.mp source
    have ok := of_decide_eq_true (componentAccepted values)
    exact ⟨ok.1, ok.2.2.1⟩

theorem booleanGuards {t state arguments parts}
    (source : booleanDeclarationReady t state arguments parts = true) :
    newNameAllowed t state parts.first parts.after arguments = true ∧ parts.typeAfter ≠ 0 := by
  simp only [booleanDeclarationReady, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at source
  exact ⟨source.1, source.2.1⟩

/-- Every object alternative, including the string fallback, checks its name. -/
theorem objectName {file arguments state before ctx scope readers object}
    (source : StoredObject.ReadBy file arguments state before ctx scope readers object) :
    let t := file.prefixBytes
    newNameAllowed t state (declarationFirst t state) (declarationAfter t state) arguments = true := by
  cases object with
  | integer =>
    have s := readIntegerDeclaration_iff.mp source
    have ok := (IntegerHeader.prefix s.visible).1
    rw [s.header] at ok
    exact ok
  | array =>
    have allowed := (arrayGuards source).1
    simp only [arrayDeclarationParts] at allowed
    exact allowed
  | boolean => exact (booleanGuards (readBooleanDeclaration_iff.mp source).ready).1
  | text k r =>
    have ok := (readTextObject_iff.mp source).accepted
    cases k with
    | string => exact ok.1
    | character =>
      have allowed := ok.1
      simp only [characterDeclarationRejected, Bool.or_eq_false_iff, Bool.not_eq_false'] at allowed
      exact allowed.1.1.1

attribute [local irreducible] fixedAfter

/-- The complete identifier at this gap is the reserved word itself. -/
theorem reserved {t : Source} {s : ParserState} {args}
    (bound : s.position ≤ t.length+1)
    (hit : fixedAfter t s.position "procedure" true ≠ 0)
    (allowed : newNameAllowed t s (declarationFirst t s) (declarationAfter t s) args = true) : False := by
  have pattern : Predicate.IdentifierPattern ("procedure".toList.map Char.toNat) = true := by decide
  obtain ⟨raw, spelling⟩ := Predicate.fixedIdentifier_source bound pattern hit
  have positive := (Predicate.fixedAfter_fields bound hit).1
  have last : declarationAfter t s = fixedAfter t s.position "procedure" true := by
    simp only [declarationAfter, declarationFirst, nameAfter, positive, ↓reduceIte,
      Named.identifierEnd_complete spelling]
  have tagged := Expressions.nameIs_fixedAfter_of_identifier t _ _ raw "procedure"
    (Nat.pos_of_ne_zero positive) spelling
  rw [Predicate.fixedAfter_skipped bound] at tagged
  have blocked : Named.forbiddenName t (declarationFirst t s) (declarationAfter t s) = true := by
    rw [last]
    exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨"procedure", by decide, rfl⟩,
      tagged.trans (decide_eq_true rfl)⟩
  simp only [newNameAllowed, blocked, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true] at allowed

theorem noSubtype {t : Source} {s : ParserState} (args : Bool)
    (missing : fixedAfter t s.position "subtype" true = 0) :
    (subtypeDeclarationAt t s args).position = 0 := by
  have absent : (subtypeDeclarationParts t s).first = 0 := by
    rw [subtypeDeclarationParts]
    dsimp only
    rw [missing]
    rfl
  have bad : newNameAllowed t s (subtypeDeclarationParts t s).first
      (subtypeDeclarationParts t s).after args = false := by
    simp only [absent, newNameAllowed, ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_and]
  simp only [subtypeDeclarationAt, bad, Bool.not_false, Bool.true_or, ↓reduceIte]
  rfl

attribute [local irreducible] ProcedureBodyNative.declaration FunctionBodyNative.declaration
  arrayTypeDeclarationAt subtypeDeclarationAt

theorem noType {t : Source} {s : ParserState} (args : Bool)
    (a : fixedAfter t s.position "type" true = 0)
    (b : fixedAfter t s.position "subtype" true = 0) : readMainType t args s = none := by
  simp only [readMainType, noArray (s := s) args a, noSubtype (s := s) args b, ne_eq,
    not_true_eq_false, ↓reduceIte]

theorem noFunction {p : MainWalk.Program} {s : MainWalk.Cursor} {next}
    (missing : fixedAfter p.file.prefixBytes s.parser.position "function" true = 0)
    (selected : p.choose s = some (.function next)) : False := by
  obtain ⟨eq, ok⟩ := MainDispatch.choose_source selected
  exact (FunctionBodyNative.declaration_stages (eq ▸ ok)).1 (.inl missing)

/-- Success of the actual walk forces the procedure branch even if the
    dispatcher tries later arms after a failed procedure reader. -/
theorem procedureChoice {p : MainWalk.Program} {s m row checks}
    (bound : s.parser.position ≤ p.file.prefixBytes.length+1)
    (hit : fixedAfter p.file.prefixBytes s.parser.position "procedure" true ≠ 0)
    (step : Step p s m row checks) : tag (p.choose s) = some .procedure := by
  have noFn : fixedAfter p.file.prefixBytes s.parser.position "function" true = 0 :=
    otherWord hit (by decide) (by decide) (by decide)
  cases step with
  | ordinary _ _ selected _ _ | expression _ selected => exact False.elim (noFunction noFn selected)
  | procedure _ _ selected _ _ => rw [selected]; rfl
  | typeDecl selected =>
    have miss := noType (s := s.parser) p.arguments (otherWord hit (by decide) (by decide) (by decide))
      (otherWord hit (by decide) (by decide) (by decide))
    have found := MainDispatch.choose_source selected
    have impossible := miss.symm.trans found
    contradiction
  | object r _ => exact False.elim (reserved bound hit (objectName r.property))

theorem objectChoice {p : MainWalk.Program} {s m row checks}
    (hit : fixedAfter p.file.prefixBytes s.parser.position "value" true ≠ 0)
    (step : Step p s m row checks) : tag (p.choose s) = some .object := by
  have noFn : fixedAfter p.file.prefixBytes s.parser.position "function" true = 0 :=
    otherWord hit (by decide) (by decide) (by decide)
  cases step with
  | ordinary _ _ selected _ _ | expression _ selected => exact False.elim (noFunction noFn selected)
  | procedure _ _ selected _ _ =>
    obtain ⟨eq, ok⟩ := MainDispatch.choose_source selected
    exact False.elim ((ProcedureBodyNative.declaration_stages (eq ▸ ok)).1
      (.inl (otherWord hit (by decide) (by decide) (by decide))))
  | typeDecl selected =>
    have miss := noType (s := s.parser) p.arguments (otherWord hit (by decide) (by decide) (by decide))
      (otherWord hit (by decide) (by decide) (by decide))
    have found := MainDispatch.choose_source selected
    have impossible := miss.symm.trans found
    contradiction
  | object _ selected => rw [selected]; rfl

end Silver.Dispatch713
