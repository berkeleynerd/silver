module

public import Silver.ScalarInitializerHeaderPhysicalSite
public import Silver.ScalarInitializerMainDeclarationPath

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Occurrence Occurrence.Mixed MainWalk ConditionNative ConditionNative.Reached

/-- Every nonterminal cursor runs the header reader on the catalogue and
physical cells at that point in the original source walk. -/
inductive HeaderCalls (w : PhysicalWorkers) {p : MainWalk.Program} {observed : MainWalk.Cursor → Prop} :
    {s final : MainWalk.Cursor} → {rows : List Declaration} → {checks : Option (List Predicate.Check)} →
      Walk p observed s final rows checks → Prop
  | done {s positive began} : HeaderCalls w (Walk.done (p := p) (observed := observed) s positive began)
  | next {s middle final row rows hc tc positive before seen}
      {step : Step p s middle row hc} {walk : Walk p observed middle final rows tc} :
      HeaderReaders w p.file s.parser s.facts.cells (mainCatalog s.parser p.library) → HeaderCalls w walk →
      HeaderCalls w (Walk.next positive before seen step walk)

theorem rowCellsTyped {p s next row}
    (src : SourceRow p s next row) (seed : ArrayBindings.Native.StorageType s.facts.cells)
    (after : Ready p next) {args stores} (entry : Inputs.Fits args p.context) (fit : s.facts.Fits args stores) :
    ArrayBindings.Native.StorageType next.facts.cells := by
  cases row with
  | none =>
    change next.facts = s.facts at src
    rw [src]
    exact seed
  | some d =>
    obtain ⟨_, form, a, admitted, same⟩ := src
    obtain ⟨v, _, matched, _, _, _⟩ := Declaration.execute entry fit form admitted
    rw [same]
    have components := after.objects.componentTypes
    rw [same] at components
    exact d.target.installCellsTyped seed _ d.rhs _ v _ matched components

theorem originalHeaderCalls (w : PhysicalWorkers) {p : MainWalk.Program} {observed s final rows checks}
    (path : Walk p observed s final rows checks) (original : p.file.Valid)
    (first : p.file.first ≤ s.parser.position) (bound : s.parser.position ≤ p.file.prefixBytes.length + 1)
    (frame : NativeFrame p s) (seed : Ready p s) {args stores}
    (entry : args.Fits p.context) (fit : s.facts.Fits args stores) (typed : ArrayBindings.Native.StorageType s.facts.cells)
    (physical : ∀ (cursor : MainWalk.Cursor) {currentStores : Stores}, NativeFrame p cursor → Ready p cursor →
      cursor.facts.Fits args currentStores → ArrayBindings.Native.StorageType cursor.facts.cells →
      HeaderReaders w p.file cursor.parser cursor.facts.cells (mainCatalog cursor.parser p.library)) : HeaderCalls w path := by
  induction path generalizing stores with
  | done _ positive began => exact .done (positive := positive) (began := began)
  | @next s middle final row rows hc tc pos before seen step walk ih =>
    have checked := step.checked original first bound seed entry fit
    obtain ⟨reached, _, fits⟩ := checked.execution
    exact .next (positive := pos) (before := before) (seen := seen) (step := step) (walk := walk) (physical s frame seed fit typed)
      (ih (Nat.le_trans first (Nat.le_of_lt checked.advances)) checked.bounded
        (frame.next step seed checked.ready checked.bounded) checked.ready fits
        (rowCellsTyped checked.rowSource typed checked.ready entry fit))

inductive SelectedHeaderCalls (w : PhysicalWorkers) {file schema globals bits library header} :
    {arguments : Bool} → {option : Option Source} → {final : MainWalk.Cursor} → {rows : List Declaration} →
    {checks : Option (List Predicate.Check)} →
      DeclarationPath file schema globals bits library header arguments option final rows checks → Prop
  | direct {final rows checks}
      {scan : ScannedDeclarations (originalMain file schema globals bits none library) header final rows checks} :
      HeaderCalls w scan.path → SelectedHeaderCalls w (DeclarationPath.direct scan)
  | argument {fallback after final rows checks} {read : readArgument file.prefixBytes header.parser = some (fallback, after)}
      {scan : let p := originalMain file schema globals bits (some fallback) library
        ScannedDeclarations p (argumentCursor p header after) final rows checks} :
      HeaderCalls w scan.path → SelectedHeaderCalls w (DeclarationPath.argument read scan)

/-- The first frame and fitting stores come from the same successful
declaration scan. The optional argument leaves all native array cells in place. -/
theorem DeclarationPath.physicalHeaders {file schema globals bits library header arguments option final rows checks}
    (path : DeclarationPath file schema globals bits library header arguments option final rows checks)
    (w : PhysicalWorkers) (valid : file.Valid) (typed : ArrayBindings.Native.StorageType header.facts.cells)
    (atCursor : ∀ (chosen : Option Source), let p := originalMain file schema globals bits chosen library
      ∀ (cursor : MainWalk.Cursor) {args stores}, NativeFrame p cursor → Ready p cursor → cursor.facts.Fits args stores →
        ArrayBindings.Native.StorageType cursor.facts.cells →
        HeaderReaders w file cursor.parser cursor.facts.cells (mainCatalog cursor.parser library)) :
    SelectedHeaderCalls w path := by
  cases path with
  | direct scan =>
    obtain ⟨args, stores, entry, fit⟩ := scan.initialStores
    exact .direct (scan := scan) (originalHeaderCalls w scan.path valid scan.first scan.bounded scan.initialFrame.toNativeFrame
      scan.ready entry fit typed (fun cursor {current} => atCursor none cursor (args := args) (stores := current)))
  | @argument fallback after final rows checks read scan =>
    obtain ⟨args, stores, entry, fit⟩ := scan.initialStores
    exact .argument (read := read) (scan := scan) (originalHeaderCalls w scan.path valid scan.first scan.bounded scan.initialFrame.toNativeFrame
      scan.ready entry fit typed (fun cursor {current} => atCursor (some fallback) cursor (args := args) (stores := current)))

end Silver.ScalarFunctions.Initializers.MainPhysical
