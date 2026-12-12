module

public import Silver.ProtectedApplicationGetterStatement
public import Silver.ProtectedApplicationProcedureStatement
public import Silver.ScalarControlSourceLeaf

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings ApplicationPackages

/-- The resolver, opening and actual traversal determine the payload before
either enclosing statement branch applies its own selection rule. -/
theorem CallTrace.payload_read {file} {s : Sources file} {c out}
    (trace : CallTrace s c out) :
    readPayload s c.site = some (c.id, c.payload s trace.parsed.rows) := by
  obtain ⟨site, id, after⟩ := c
  have head := (resolve_iff trace.originBound).mpr trace.header
  simp only [readPayload, head, bind, Option.bind_some, trace.call.entered, trace.call.traversal.read]
  rfl

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ApplicationPackages ScalarFunctions
open ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarExpression.Native ControlBlocks ProcedureCallNative

/-- Decode the branch actually selected by Application_Basic. Getter syntax
comes from its protected-head reader; acquiring calls retain the resolver's
native payload traversal. Once either branch is selected, a failed decode
does not retry Basic_Body. Every native fallthrough uses the existing leaf. -/
noncomputable def block {file : OriginalFile} (site : BasicStatement.Site file) : Option Block :=
  let f := frame site
  if f.enabled = true then
    if f.rhs ≠ 0 then
      if f.scalar ≠ 0 ∨ f.flag ≠ 0 then
        if ((originalCalls site).getter f.rhs f.kind).after ≠ 0 then
          (Getter.read file site.ctx.model site.catalog NativeInput.ordinary.mask (inputs site) f.rhs f.kind).map
            (fun call => .basic (getterStatement site call) .empty)
        else BasicStatement.Site.block site
      else BasicStatement.Site.block site
    else if f.input.allowProcedureCalls = true then
      match resolver.eval f.text f.ctx f.catalog f.procedures f.input.scan.position with
      | none => BasicStatement.Site.block site
      | some (id, _) =>
        if acquiring f.catalog id = true then
          (readPayload site.sources site.procedure).map (fun (callee, payload) =>
            .procedure (ProcedureCall.originalStatement site.procedure payload callee) .empty)
        else BasicStatement.Site.block site
    else BasicStatement.Site.block site
  else BasicStatement.Site.block site

theorem block_fallback {file : OriginalFile} {site : BasicStatement.Site file}
    (source : Fallthrough (originalCalls site) (frame site)) : block site = BasicStatement.Site.block site := by
  cases source <;> simp_all [block]

/-- A written getter fixes the exact assignment node. Its native nonzero
cursor follows from the same read and source extent, not a chosen witness. -/
theorem block_getter {file : OriginalFile} {site : BasicStatement.Site file}
    (enabled : (frame site).enabled = true) (assignment : (frame site).rhs ≠ 0)
    (target : (frame site).scalar ≠ 0 ∨ (frame site).flag ≠ 0)
    {call : WrittenCall ReadExpression}
    (source : Getter.At file site.ctx.model site.catalog (inputs site) (frame site).rhs (frame site).kind call) :
    block site = some (.basic (getterStatement site call) .empty) := by
  have decoded := (Getter.read_iff (mask := NativeInput.ordinary.mask) (rhs_bounded site)).mpr source
  have value := original_getter_projection site (frame site).rhs (frame site).kind (rhs_bounded site)
  rw [decoded] at value
  have present : ((originalCalls site).getter (frame site).rhs (frame site).kind).after ≠ 0 := by
    rw [value]
    change call.args.after ≠ 0
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt (source.associations (rhs_bounded site)).2.1)
  simp only [block, ite_eq_left enabled, ite_eq_left assignment, ite_eq_left target,
    ite_eq_left present, decoded, Option.map_some]

theorem GetterReading.block {file site call} (reading : GetterReading (file := file) site call) :
    block site = some (.basic (getterStatement site call) .empty) :=
  block_getter reading.enabled reading.assignment reading.target reading.source

/-- An acquiring call is decoded without asserting that Basic_Body's
assignment selector ran. The common native trace supplies the same payload. -/
theorem block_procedure {file : OriginalFile} {site : BasicStatement.Site file} {id after out}
    (enabled : (frame site).enabled = true) (assignment : (frame site).rhs = 0)
    (trace : CallTrace site.sources ⟨site.procedure, id, after⟩ out)
    (acquired : acquiring site.catalog id = true) :
    block site = some (.procedure (ProcedureCall.originalStatement site.procedure
      ((Invocation.mk site.procedure id after).payload site.sources trace.parsed.rows) id) .empty) := by
  have head := (resolve_iff trace.originBound).mpr trace.header
  have permission : (frame site).input.allowProcedureCalls = true := trace.enabled
  have resolved : resolver.eval (frame site).text (frame site).ctx (frame site).catalog
      (frame site).procedures (frame site).input.scan.position = some (id, after) := head
  have chosen : acquiring (frame site).catalog id = true := acquired
  rw [block, ite_eq_left enabled, ite_eq_right (not_not_intro assignment), ite_eq_left permission, resolved]
  simp only [chosen, ↓reduceIte, trace.payload_read, Option.map_some]

theorem ProcedureReading.block {file site layout id after trace}
    (reading : ProcedureReading (file := file) site layout id after trace) :
    block site = some (.procedure (procedureStatement site id after trace) .empty) :=
  block_procedure reading.enabled reading.assignment trace reading.acquired

end Silver.Packages.ProtectedObjects.ApplicationBasic
