module

public import Silver.ScalarProcedureCallNativeGuards
public import Silver.ScalarOutputBasicDispatch
public import Silver.ProcedureCallEffectTransfer

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings ApplicationPackages SourceBridge

structure Invocation where
  site : Site
  id : Identity
  after : Nat

def Invocation.head (c : Invocation) : Head := some (c.id, c.after)
def Invocation.item (c : Invocation) := signature c.site.catalog c.site.locals c.head
def Invocation.limit (c : Invocation) := formalLimit c.site.catalog c.site.locals c.head
def Invocation.lastSlot (c : Invocation) := c.item.formalFirst + c.item.count - 1
def Invocation.slots (c : Invocation) := ProcedureCallNative.slots c.item
def Invocation.openAt (c : Invocation) := fixedAfter c.site.text.bytes c.after "(" false

def Invocation.initial (c : Invocation) (cursor : Nat) : Frame :=
  ⟨cursor, false, fun _ => {}, c.site.before, c.id.hiddenWrites c.site.catalog.library⟩

def Invocation.opening (c : Invocation) : Option Frame :=
  let info := c.site.catalog.library
  if !within (c.id.hiddenReads info) info.states.length || !within (c.id.hiddenWrites info) info.states.length then none
  else if c.item.count > 0 then
    if c.item.formalFirst = 0 ∨ c.item.formalFirst > c.limit ∨ c.item.count > c.limit - c.item.formalFirst + 1 then none
    else if c.openAt = 0 then none else some (c.initial c.openAt)
  else if c.openAt ≠ 0 then none else some (c.initial c.after)

def Invocation.afterFlow (c : Invocation) (flow : Flow) : Flow :=
  {flow with path := (ProcedureEffects.ofMetadata c.item.effects).afterCall flow.path}

/-- A procedure transfers the selected metadata into the caller's scan before
the remaining package range resets. Explicit writable actuals have already
been checked against the original incoming path. -/
def Invocation.applyEffects (c : Invocation) (state : ApplicationScan) : ApplicationScan :=
  {state with scan := ProcedureEffects.CallTransfer.apply c.site.before.scan.facts.path c.item.effects state.scan}

def Invocation.finish (c : Invocation) (f : Frame) (checked : ApplicationScan) : ApplicationScan :=
  let info := c.site.catalog.library
  let merged := c.applyEffects checked
  let result := {merged with reads := stateUnion checked.reads (c.id.hiddenReads info), writes := stateUnion checked.writes f.writes}
  let result := match c.id with
    | .localProcedure _ => result
    | .libraryProcedure id => (List.range' 1 info.states.length).foldl (c.site.resetState f.writes)
        {result with directCallees := result.directCallees.set (id - 1) true}
  let packageCall := match c.id with | .localProcedure _ => false | .libraryProcedure _ => true
  {result with scan := {result.scan with assigned := result.scan.assigned || packageCall, position := f.cursor}}

structure Work where
  rows : Frame
  scan : ApplicationScan

inductive Loop | actuals | guards

def Loop.eval (c : Invocation) (read : ReadInput) (st : Work) : Loop → Option Work
  | .actuals => do
    let rows ← c.site.parseRows read c.id c.after c.item.formalFirst c.lastSlot st.rows c.slots
    pure ⟨rows, rows.result⟩
  | .guards => do
    let checked ← c.site.checkRows read c.id c.after c.slots st.rows.rows st.scan c.slots
    pure {st with scan := checked}

def Loop.render : Loop → List String
  | .actuals => expectedTokens "for Ordinal in First .. Last loop" ++
      expectedTokens "pragma Loop_Invariant (Cursor in 1 .. Text'Last + 1);" ++
      expectedTokens "pragma Loop_Invariant (for all A of Actuals => A.First <= Text'Last + 1" ++
      expectedTokens "and then A.Target.Scalar <= Context.Scalar_Names.Count);" ++
      expectedTokens "Association := (if Head.Origin = Local_Procedure then" ++
      expectedTokens "Procedure_Association (Text, Cursor, Locals, First, Last, Ordinal, Named)" ++
      expectedTokens "else Package_Association (Text, Cursor, Catalog.Library_Info, First, Last, Ordinal, Named));" ++
      expectedTokens "if Association.Formal = 0 or else Actuals (Association.Formal).After /= 0 then return Invalid_Body (Input); end if;" ++
      expectedTokens "Named := Association.Named;" ++
      expectedTokens "Selected := Association.Formal;" ++
      expectedTokens "Actuals (Selected) := Procedure_Payload (Text, Context, Association.Payload_First, Input.Facts," ++
      expectedTokens "Catalog, Procedure_Formal (Catalog, Locals, Head, Selected));" ++
      expectedTokens "if Actuals (Selected).After = 0 then return Invalid_Body (Input); end if;" ++
      expectedTokens "Result.Reads := Scalar_Expressions.Union_Reads (Result.Reads, Actuals (Selected).Reads);" ++
      expectedTokens "if Actuals (Selected).State /= 0 then Writes (Actuals (Selected).State) := True; end if;" ++
      expectedTokens "Cursor := Take_Token (Text, Actuals (Selected).After, (if Ordinal = Last then Right_Parenthesis else Comma));" ++
      expectedTokens "if Cursor = 0 then return Invalid_Body (Input); end if;" ++
      expectedTokens "end loop;"
  | .guards => expectedTokens "for I in Actuals'Range loop" ++
      expectedTokens "if Actuals (I).After = 0 or else" ++
      expectedTokens "(for some S in 1 .. Catalog.Library_Info.State_Count => Hidden_Writes (S) and then Actuals (I).Reads.State_Reads (S))" ++
      expectedTokens "then return Invalid_Body (Input); end if;" ++
      expectedTokens "if Actuals (I).Object.Present then" ++
      expectedTokens "Result.Assigned := True;" ++
      expectedTokens "if Actuals (I).State /= 0 and then (Hidden_Reads (Actuals (I).State) or Hidden_Writes (Actuals (I).State))" ++
      expectedTokens "then return Invalid_Body (Input); end if;" ++
      expectedTokens "for J in Actuals'Range loop" ++
      expectedTokens "if I /= J and then not Sibling_Disjoint (Text, Context, Input.Facts, Catalog, Actuals (I)," ++
      expectedTokens "Actuals (J), Procedure_Formal (Catalog, Locals, Head, J))" ++
      expectedTokens "then return Invalid_Body (Input); end if;" ++
      expectedTokens "end loop;" ++
      expectedTokens "if Actuals (I).Target.Scalar /= 0 then" ++
      expectedTokens "Result.Facts.Values (Actuals (I).Target.Scalar) := Procedure_Formal (Catalog, Locals, Head, I).Bounds;" ++
      expectedTokens "end if;" ++
      expectedTokens "end if;" ++
      expectedTokens "end loop;"

structure CallBody where
  parse : Loop
  check : Loop

def callBody : CallBody := ⟨.actuals, .guards⟩

def CallBody.eval (b : CallBody) (c : Invocation) (read : ReadInput) : Option ApplicationScan := do
  let start ← c.opening
  let parsed ← b.parse.eval c read ⟨start, start.result⟩
  let checked ← b.check.eval c read parsed
  let result := c.finish checked.rows checked.scan
  if result.scan.position > c.site.before.scan.position ∧
      ApplicationPackageCalls.bodyValidCheck c.site.text.bytes c.site.ctx result.scan = true then some result else none

def CallBody.render (b : CallBody) : List String :=
  expectedTokens "Item : constant Procedures.Signature := Procedure_Signature (Catalog, Locals, Head);" ++
      expectedTokens "Limit : constant Procedures.Formal_Count := Procedure_Formal_Limit (Catalog, Locals, Head);" ++
      expectedTokens "Hidden_Reads : constant Packages.State_Set := (if Head.Origin = Library_Procedure then" ++
      expectedTokens "Catalog.Library_Info.Routines (Head.Library_Id).May_Read else Packages.Empty_State_Set);" ++
      expectedTokens "Hidden_Writes : constant Packages.State_Set := (if Head.Origin = Library_Procedure then" ++
      expectedTokens "Catalog.Library_Info.Routines (Head.Library_Id).May_Write else Packages.Empty_State_Set);" ++
      expectedTokens "Writes : Packages.State_Set := Hidden_Writes;" ++
      expectedTokens "Result : Body_Scan (Input.Count) := Input;" ++
      expectedTokens "Cursor : Literal_Position := Head.After;" ++
      expectedTokens "Named : Boolean := False;" ++
      expectedTokens "begin" ++
      expectedTokens "if not Packages.Within (Hidden_Reads, Catalog.Library_Info.State_Count)" ++
      expectedTokens "or else not Packages.Within (Hidden_Writes, Catalog.Library_Info.State_Count)" ++
      expectedTokens "then return Invalid_Body (Input); end if;" ++
      expectedTokens "if Item.Count > 0 then" ++
      expectedTokens "if Item.Formal_First = 0 or else Item.Formal_First > Limit or else Item.Count > Limit - Item.Formal_First + 1" ++
      expectedTokens "then return Invalid_Body (Input); end if;" ++
      expectedTokens "Cursor := Take_Token (Text, Cursor, Left_Parenthesis);" ++
      expectedTokens "if Cursor = 0 then return Invalid_Body (Input); end if;" ++
      expectedTokens "declare" ++
      expectedTokens "First : constant Procedures.Formal_Index := Item.Formal_First;" ++
      expectedTokens "Last : constant Procedures.Formal_Index := First + Item.Count - 1;" ++
      expectedTokens "Actuals : Checked_Actuals (First .. Last) := (others => (others => <>));" ++
      expectedTokens "Association : Actual_Association;" ++
      expectedTokens "Selected : Procedures.Formal_Index;" ++
      expectedTokens "begin" ++ b.parse.render ++ b.check.render ++ expectedTokens "end;" ++
      expectedTokens "elsif Take_Token (Text, Cursor, Left_Parenthesis) /= 0 then return Invalid_Body (Input);" ++
      expectedTokens "end if;" ++
      expectedTokens "Result.Reads.State_Reads := Packages.Union (Result.Reads.State_Reads, Hidden_Reads);" ++
      ProcedureEffects.CallTransfer.rendered ++
      expectedTokens "Result.Writes := Packages.Union (Result.Writes, Writes);" ++
      expectedTokens "if Head.Origin = Library_Procedure then" ++
      expectedTokens "Result.Reads.Direct_Callees (Head.Library_Id) := True;" ++
      expectedTokens "for S in 1 .. Catalog.Library_Info.State_Count loop" ++
      expectedTokens "if Writes (S) and then Catalog.Library_Info.States (S).Kind = Functions.Integer_Kind" ++
      expectedTokens "and then Visible_State (Text, Context, Catalog.Library_Info, S)" ++
      expectedTokens "then" ++
      expectedTokens "declare Cell : constant Scalar_Expressions.Binding_Count := Scalar_Expressions.Lookup" ++
      expectedTokens "(Text, Context.Scalar_Names, Catalog.Library_Info.States (S).Name.First," ++
      expectedTokens "Catalog.Library_Info.States (S).Name.After);" ++
      expectedTokens "begin" ++
      expectedTokens "if Cell /= 0 then Result.Facts.Values (Cell) := Context.Scalar_Names.Items (Cell).Declared_Bounds; end if;" ++
      expectedTokens "end;" ++
      expectedTokens "end if;" ++
      expectedTokens "end loop;" ++
      expectedTokens "end if;" ++
      expectedTokens "Result.Assigned := Result.Assigned or else Head.Origin = Library_Procedure;" ++
      expectedTokens "Result.Position := Cursor;" ++
      expectedTokens "return (if Cursor > Input.Position and then Valid_Body (Text, Context, Result) then Result else Invalid_Body (Input));" ++
      expectedTokens "end Procedure_Call;"

def run (c : Invocation) (read : ReadInput) : ApplicationScan :=
  (callBody.eval c read).getD (Basic.invalid c.site.before)

inductive OpeningAt (c : Invocation) : Frame → Prop
  | bare : c.item.count = 0 → c.openAt = 0 → OpeningAt c (c.initial c.after)
  | actuals : 0 < c.item.count → 0 < c.item.formalFirst → c.item.formalFirst ≤ c.limit →
    c.item.count ≤ c.limit - c.item.formalFirst + 1 → c.openAt ≠ 0 → OpeningAt c (c.initial c.openAt)

attribute [local irreducible] Invocation.item Invocation.limit Invocation.openAt Invocation.initial
  Identity.hiddenReads Identity.hiddenWrites within Site.parseRows Site.checkRows Invocation.finish
  ApplicationPackageCalls.bodyValidCheck

theorem opening_source {c : Invocation} {start} (entered : c.opening = some start) :
    let info := c.site.catalog.library
    within (c.id.hiddenReads info) info.states.length = true ∧ within (c.id.hiddenWrites info) info.states.length = true ∧
      OpeningAt c start := by
  unfold Invocation.opening at entered
  dsimp only at entered ⊢
  split at entered
  · cases entered
  · rename_i masks
    have allowed := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr masks)
    refine ⟨by simpa using allowed.1, by simpa using allowed.2, ?_⟩
    split at entered
    · rename_i count
      split at entered
      · cases entered
      · rename_i window
        split at entered
        · cases entered
        · rename_i opened
          cases Option.some.inj entered
          exact .actuals count (by omega) (by omega) (by omega) opened
    · rename_i zero
      split at entered
      · cases entered
      · rename_i bare
        cases Option.some.inj entered
        exact .bare (by omega) (Classical.not_not.mp bare)

structure CallAt (c : Invocation) (read : ReadInput) (start parsed : Frame) (entries : List Written)
    (checked result : ApplicationScan) : Prop where
  readsInRange : within (c.id.hiddenReads c.site.catalog.library) c.site.catalog.library.states.length = true
  writesInRange : within (c.id.hiddenWrites c.site.catalog.library) c.site.catalog.library.states.length = true
  opening : OpeningAt c start
  traversal : RowsAt c.site read c.id c.after c.item.formalFirst c.lastSlot start c.slots entries parsed
  guardFold : c.site.checkRows read c.id c.after c.slots parsed.rows parsed.result c.slots = some checked
  finished : result = c.finish parsed checked
  advances : c.site.before.scan.position < result.scan.position
  valid : ApplicationPackageCalls.bodyValidCheck c.site.text.bytes c.site.ctx result.scan = true

theorem run_original {c : Invocation} {read} (accepted : (run c read).scan.position ≠ 0) :
    ∃ start parsed entries checked, CallAt c read start parsed entries checked (run c read) := by
  cases result : callBody.eval c read with
  | none => exact False.elim (accepted (by rw [run, result]; rfl))
  | some finish =>
    rw [run, result]
    change ∃ start parsed entries checked, CallAt c read start parsed entries checked finish
    cases opened : c.opening with
    | none => simp [CallBody.eval, opened] at result
    | some start =>
      cases physical : c.site.parseRows read c.id c.after c.item.formalFirst c.lastSlot start c.slots with
      | none => simp [CallBody.eval, opened, callBody, Loop.eval, physical] at result
      | some parsed =>
        cases guardFold : c.site.checkRows read c.id c.after c.slots parsed.rows parsed.result c.slots with
        | none => simp [CallBody.eval, opened, callBody, Loop.eval, physical, guardFold] at result
        | some checked =>
          simp only [CallBody.eval, opened, callBody, Loop.eval, physical, guardFold, bind, Option.bind_some, pure] at result
          split at result
          · rename_i valid
            cases Option.some.inj result
            obtain ⟨reads, writes, opening⟩ := opening_source opened
            obtain ⟨entries, traversed⟩ := parse_original physical
            exact ⟨start, parsed, entries, checked, reads, writes, opening, traversed, guardFold, rfl, valid.1, valid.2⟩
          · cases result

/-- Every formal-order row in an accepted nonempty or empty call has a
written source occurrence, the corresponding exact payload, and all checks. -/
theorem CallAt.formals {c read start parsed entries checked result}
    (source : CallAt c read start parsed entries checked result) {slot} (member : slot ∈ c.slots) :
    ∃ r ∈ entries, r.selection.formal = slot ∧ parsed.rows slot = r.actual ∧ SlotGuards c.site read c.id c.after c.slots parsed.rows slot := by
  have guard := checkRows_guards source.guardFold slot member
  rcases source.traversal.origin guard.present with earlier | ⟨r, present, selected⟩
  · cases source.opening <;> exact False.elim (earlier (by unfold Invocation.initial; rfl))
  · exact ⟨r, present, selected, selected ▸ source.traversal.installed r present, guard⟩

def callHeader := expectedTokens "(Text : String; Context : Body_Context; Input : Body_Scan; Catalog : Function_Catalog;" ++
      expectedTokens "Locals : Procedures.Metadata; Head : Procedure_Head) return Body_Scan"
structure CallChecked (tokens : List String) : Prop where
  declaration : functionHeader "procedure_call" ";" tokens = some (callHeader ++ expectedTokens "with Global => null," ++
      expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" ++
      expectedTokens "and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Input)" ++
      expectedTokens "and then Valid_Function_Catalog (Text, Catalog) and then Procedures.Valid_Metadata (Text, Locals)" ++
      expectedTokens "and then Valid_Procedure_Head (Catalog, Locals, Head) and then Head.After in Input.Position + 1 .. Text'Last + 1," ++
      expectedTokens "Post => (Runtime => Procedure_Call'Result.Count = Input.Count and then Valid_Body (Text, Context, Procedure_Call'Result)" ++
      expectedTokens "and then (Procedure_Call'Result.Position = 0 or else Procedure_Call'Result.Position > Input.Position)," ++
      expectedTokens "Static => (if Procedure_Call'Result.Position /= 0 then" ++
      expectedTokens "(declare Effects : constant Procedures.Effect_Summary := Procedure_Signature (Catalog, Locals, Head).Effects;" ++
      expectedTokens "begin Procedure_Call'Result.Facts.Path = (Input.Facts.Path with delta" ++
      expectedTokens "Invalid_Rejected => Input.Facts.Path.Invalid_Rejected or Effects.Rejects_Invalid)" ++
      expectedTokens "and then Procedure_Call'Result.Output_On_Invalid =" ++
      expectedTokens "(Input.Output_On_Invalid or (Input.Facts.Path.Invalid_Reachable and Effects.Output_On_Invalid))" ++
      expectedTokens "and then Procedure_Call'Result.Direct_Uses = Input.Direct_Uses" ++
      expectedTokens "and then Procedure_Call'Result.Called_Uses = Names.Union (Input.Called_Uses, Effects.Transitive_Uses)" ++
      expectedTokens "and then Procedure_Call'Result.Output = (Input.Output or Names.May_Output (Effects.Transitive_Uses)))))")
  header : functionHeader "procedure_call" "is" tokens = some callHeader
  body : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "procedure_call" tokens = some callBody.render

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
