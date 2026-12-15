module

public import Silver.ProtectedCurrentHistoryAgreement
public import Silver.ProtectedRoutineAgreement
public import Silver.ProtectedMainReadingAgreement
public import Silver.ProtectedCurrentReading

@[expose] public section

namespace Silver.Packages.ProtectedObjects.BodyFrame
open PackageBindings

theorem Entry.owned {text outer info saved inner} (entry : Entry text outer info saved inner) :
    info.protectedObject ≠ {} := by
  intro absent
  have spelling := entry.spelling
  simp only [absent, sameName, validName] at spelling
  simp at spelling

end Silver.Packages.ProtectedObjects.BodyFrame

namespace Silver.ApplicationAdmission.Current
open Compose Predicate Packages PackageBindings ApplicationUnits ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.Occurrence.Mixed ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Packages.ProtectedObjects MainPhysical

variable {sources : Bundle}
  {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
  {reader cells base ambient calls result}
  {parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result}

theorem InitialInventory.agree {specified p₁ l₁ checks₁ p₂ l₂ checks₂}
    (one : InitialInventory parsed specified p₁ l₁ checks₁)
    (two : InitialInventory parsed specified p₂ l₂ checks₂) :
    p₁ = p₂ ∧ l₁ = l₂ ∧ checks₁ = checks₂ := by
  have first := one.checked
  have second := two.checked
  dsimp only at first second
  rcases first with ⟨absent, pEq, libraryEq, checksEq⟩ |
    ⟨saved, inner, rows, ended, entry, history, _, _, inventory⟩
  · rcases second with ⟨_, pEq', libraryEq', checksEq'⟩ |
      ⟨_, _, _, _, entry', _⟩
    · exact ⟨pEq.trans pEq'.symm, libraryEq.trans libraryEq'.symm, checksEq.trans checksEq'.symm⟩
    · exact False.elim (entry'.owned absent)
  · rcases second with ⟨absent, _⟩ |
      ⟨saved', inner', rows', ended', entry', history', _, _, inventory'⟩
    · exact False.elim (entry.owned absent)
    · obtain ⟨rfl, rfl⟩ := entry.unique entry'
      obtain ⟨rfl, rfl⟩ := history.unique history'
      exact inventory.agree inventory'

private theorem stateRows_equal {text : Source} {left right : List (StateObject × ObjectSyntax)}
    (order : left.map Prod.fst = right.map Prod.fst)
    (one : ∀ row ∈ left, row.2.SourceAt text row.1.before.globals row.1.before.info false row.1.object)
    (two : ∀ row ∈ right, row.2.SourceAt text row.1.before.globals row.1.before.info false row.1.object) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> first | rfl | cases order
  | cons head rest ih =>
    cases right with
    | nil => cases order
    | cons head' rest' =>
      obtain ⟨row, syntax₁⟩ := head
      obtain ⟨row', syntax₂⟩ := head'
      obtain ⟨same, tail⟩ := List.cons.inj order
      change row = row' at same
      cases same
      cases (one (row, syntax₁) List.mem_cons_self).unique (two (row, syntax₂) List.mem_cons_self)
      exact congrArg (List.cons _) (ih tail
        (fun item member => one item (List.mem_cons_of_mem _ member))
        (fun item member => two item (List.mem_cons_of_mem _ member)))

/-- All package inventories identify every protected and ordinary routine,
including unused routines, through their same source-selected installations. -/
theorem PackageInventory.unique {physical} (one two : PackageInventory physical parsed) : one = two := by
  rcases one with ⟨specified, initialP, initialL, p, library, actions, routines, actionSource,
    initial, initialLocals, routineSource, ready, locals, states, order, stateSource, stateChecks⟩
  rcases two with ⟨specified', initialP', initialL', p', library', actions', routines', actionSource',
    initial', initialLocals', routineSource', ready', locals', states', order', stateSource', stateChecks'⟩
  cases specified.unique specified'
  obtain ⟨rfl, rfl, rfl⟩ := actionSource.agree actionSource'
  obtain ⟨rfl, rfl, rfl⟩ := routineSource.agree routineSource'
  cases stateRows_equal (order.trans order'.symm) stateSource stateSource'
  rfl

theorem MainReading.unique {physical other mainAmbient}
    (one two : MainReading physical parsed other mainAmbient) : one = two := by
  rcases one with ⟨inventory, main, _, _, _, _, _⟩
  rcases two with ⟨inventory', main', _, _, _, _, _⟩
  cases inventory.unique inventory'
  cases main.unique main'
  rfl

end Silver.ApplicationAdmission.Current
