module

public import Silver.ApplicationPackageOriginalAssembly
public import Silver.ApplicationPackageUnitHistoryUnique
public import Silver.ApplicationPackageSpecificationSyntaxUnique
public import Silver.ApplicationPackageMainHeaderSyntaxUnique

@[expose] public section

namespace Silver.ApplicationPackageOriginal
open Compose ApplicationAdmission ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageInitializers
open ApplicationPackageBodies.SourceSyntax ApplicationPackageRoutineSources

private theorem ordered_unique {α β : Type} {key : α → β} {left right : List α}
    (order : left.map key = right.map key)
    (cells : ∀ l ∈ left, ∀ r ∈ right, key l = key r → l = r) : left = right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons => cases order
  | cons head tail ih =>
    cases right with
    | nil => cases order
    | cons head' tail' =>
      have parts := List.cons.inj order
      have first := cells head List.mem_cons_self head' List.mem_cons_self parts.1
      have rest := ih parts.2 (fun l hl r hr => cells l (List.mem_cons_of_mem _ hl) r (List.mem_cons_of_mem _ hr))
      exact congr (congrArg List.cons first) rest

private theorem objectRows_unique {α : Type} {text localObject}
    (frame : α → ParserState) (info : α → PackageBindings.Metadata) (result : α → ObjectResult)
    {left right : List (α × ObjectSyntax)} (order : left.map Prod.fst = right.map Prod.fst)
    (one : ∀ item ∈ left, item.2.SourceAt text (frame item.1) (info item.1) localObject (result item.1))
    (two : ∀ item ∈ right, item.2.SourceAt text (frame item.1) (info item.1) localObject (result item.1)) :
    left = right := by
  apply ordered_unique order
  rintro ⟨row, syntax₁⟩ first ⟨row', syntax₂⟩ second same
  change row = row' at same
  cases same
  exact congrArg (Prod.mk row) (ObjectSyntax.SourceAt.unique (one _ first) (two _ second))

private theorem localHeader_unique {reader calls text} {left right : RoutineLocalHeader}
    (one : left.SourceAt reader calls text) (two : right.SourceAt reader calls text)
    (routine : left.routine = right.routine) : left = right := by
  rcases left with ⟨row, info, entry, objects⟩
  rcases right with ⟨row', info', entry', objects'⟩
  change row = row' at routine
  cases routine
  obtain ⟨frames, metadata, entered, order, originals⟩ := one
  obtain ⟨frames', metadata', entered', order', originals'⟩ := two
  cases frames.unique frames'
  cases metadata.trans metadata'.symm
  cases entered.trans entered'.symm
  cases objectRows_unique (fun r : LocalObject => r.before.frame) (fun _ => info) LocalObject.object
    (order.trans order'.symm) originals originals'
  rfl

private theorem localHeaders_unique {reader calls text rows left right}
    (one : RoutineLocalHeadersAt reader calls text rows left) (two : RoutineLocalHeadersAt reader calls text rows right) :
    left = right :=
  ordered_unique (one.1.trans two.1.symm)
    (fun l hl r hr => localHeader_unique (one.2 l hl) (two.2 r hr))

/-- Original specification, state, completion and local-header inventories
agree in their actual declaration order, including raw RHSs and bounds. -/
theorem PackageSyntax.unique {reader completion calls sources result parsed readers}
    (one two : @PackageSyntax reader completion calls sources result parsed readers) : one = two := by
  rcases one with ⟨first, last, rows, started, specified, _, _, states, order, objects,
    entries, routines, headers, locals⟩
  rcases two with ⟨first', last', rows', started', specified', _, _, states', order', objects',
    entries', routines', headers', locals'⟩
  cases SpecificationStart.loop.inj (started.symm.trans started')
  obtain ⟨sameRows, sameExit⟩ := specified.unique specified'
  cases sameRows
  cases SpecificationExit.ready.inj sameExit
  cases objectRows_unique (fun r : StateObject => r.before.globals) (fun r => r.before.info) StateObject.object
    (order.trans order'.symm) objects objects'
  cases routines.unique routines' (fun row member => (parsed.history.layouts row member).2)
  cases localHeaders_unique locals locals'
  rfl

end Silver.ApplicationPackageOriginal

namespace Silver.ApplicationPackageInitializers
open Compose

theorem MainInventory.SourceAt.unique {text arguments entry final left right}
    (one : MainInventory.SourceAt text arguments entry final left)
    (two : MainInventory.SourceAt text arguments entry final right) : left = right := by
  rcases left with ⟨strings, integers, booleans, initialChecks, boolChecks, functions, procedures⟩
  rcases right with ⟨strings', integers', booleans', initialChecks', boolChecks', functions', procedures'⟩
  cases (declarations_unique one.strings two.strings).1
  cases (scalar_declarations_unique one.integers two.integers).1
  cases (initializer_trace_unique one.initializerChecks two.initializerChecks).1
  obtain ⟨sameBooleans, sameChecks, _⟩ := boolean_declarations_unique one.booleans two.booleans
  cases sameBooleans
  cases sameChecks
  obtain ⟨sameFunctions, sameProcedures⟩ := one.callables.unique two.callables
  cases sameFunctions
  cases sameProcedures
  rfl

end Silver.ApplicationPackageInitializers

namespace Silver.ApplicationPackageOriginal
open ApplicationPackageBodies.SourceSyntax ApplicationPackageInitializers

theorem MainSyntax.unique {reader completion calls sources result parsed library other readers packages}
    (one two : @MainSyntax reader completion calls sources result parsed library other readers packages) :
    one = two := by
  rcases one with ⟨inventory, code, declarations, body, headers, originals⟩
  rcases two with ⟨inventory', code', declarations', body', headers', originals'⟩
  cases MainInventory.SourceAt.unique declarations declarations'
  cases TailCodeAt.unique body body'
  cases ApplicationPackageScalarHeaders.MainHeaders.SourceAt.unique originals originals'
  rfl

/-- This compares arbitrary original-source witnesses, before selecting an
admission proof, checking obligations or invoking any external tool. -/
theorem SourceMeaning.unique {library reader packageReaders mainLibrary mainOther mainReaders other sources}
    (one two : SourceMeaning library reader packageReaders mainLibrary mainOther mainReaders other sources) :
    one = two := by
  rcases one with ⟨parsed, package, main⟩
  rcases two with ⟨parsed', package', main'⟩
  cases parsed.unique parsed'
  cases package.unique package'
  cases main.unique main'
  rfl

end Silver.ApplicationPackageOriginal
