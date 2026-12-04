module

public import Silver.ScalarInitializerApplicationReading

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Occurrence ApplicationAdmission ApplicationPackageDeclarations ApplicationPackageBodies

/-- The original unit body initializes its inputs before reading the source.
Different native scratch stores have the same returned globals and metadata,
including when a unit is rejected. -/
theorem Imports.readUnit_scratch (imports : Imports) (reader : BooleanElaboration.Native.Reader) (file : OriginalFile)
    (length : file.prefixBytes.length ≤ maxSourceLength) (left right : ApplicationNative.Locals)
    (text : Source) (exports : ParserState) (info : PackageBindings.Metadata) :
    imports.readUnit reader file length left text exports info = imports.readUnit reader file length right text exports info := by
  let calls := imports.unit reader file length
  have meaning (scratch : ApplicationNative.Locals) :
      let out := imports.readUnit reader file length scratch text exports info
      match startUnit calls text exports info with
      | .returned result => out = result
      | .continued state => UnitExecution (unitStep calls text) state out :=
    ApplicationPackageUnit.Native.body_simulation
      (unit_total imports reader file length (unitLocals scratch text exports info)).choose_spec
  have one := meaning left
  have two := meaning right
  dsimp only at one two
  cases started : startUnit calls text exports info with
  | returned result => rw [started] at one two; exact one.trans two.symm
  | continued state => rw [started] at one two; exact one.unique two

attribute [local irreducible] Imports.readUnit PackageMain.invoke

theorem Imports.wrapper_scratch (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (sources : ApplicationUnits.Bundle) (represented : sources.Representable) (left right : ApplicationNative.Locals) :
    imports.wrapper reader sources represented left = imports.wrapper reader sources represented right := by
  have units : imports.readUnit reader (.packed sources .packageBody) (bodyLength represented) left =
      imports.readUnit reader (.packed sources .packageBody) (bodyLength represented) right := by
    funext text exports info
    exact imports.readUnit_scratch reader _ _ left right text exports info
  have main : (fun bundle exports info => PackageMain.invoke (packedCalls imports.main bundle exports info)
      left bundle exports info) = (fun bundle exports info => PackageMain.invoke (packedCalls imports.main bundle exports info)
      right bundle exports info) := by
    funext bundle exports info
    simp only [PackageMain.invoke_result]
  unfold wrapper
  rw [units, main]

/-- The wrapper's complete answer is determined by its source bundle for
every initial native local store and both acceptance outcomes. -/
theorem Imports.analysis_scratch (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    {sources : ApplicationUnits.Bundle} (represented : sources.Representable) (left right : ApplicationNative.Locals)
    (first : left .bundle "sources" = sources) (second : right .bundle "sources" = sources) :
    ApplicationAdmission.Native.analyzeBody.eval
      (ApplicationAdmission.Native.modelCallees (imports.wrapper reader sources represented left)) left =
    ApplicationAdmission.Native.analyzeBody.eval
      (ApplicationAdmission.Native.modelCallees (imports.wrapper reader sources represented right)) right := by
  rw [ApplicationAdmission.Native.analyzeBody_meaning, ApplicationAdmission.Native.analyzeBody_meaning, first, second,
    imports.wrapper_scratch reader sources represented left right]

variable {imports : Imports} {reader : BooleanElaboration.Native.Reader} {sources : ApplicationUnits.Bundle}
  {represented : sources.Representable} {ambient : ApplicationNative.Locals} {answer : AnalysisResult}

def Program.atScratch (program : Program imports reader sources represented ambient answer) (scratch : ApplicationNative.Locals) :
    Program imports reader sources represented scratch answer :=
  {program with
    unitResult := (imports.readUnit_scratch reader _ _ scratch ambient _ _ _).trans program.unitResult
    mainResult := (PackageMain.invoke_result _ scratch _ _ _).trans
      ((PackageMain.invoke_result _ ambient _ _ _).symm.trans program.mainResult)}

variable {program : Program imports reader sources represented ambient answer}

def Program.Reading.atScratch (reading : program.Reading) (scratch : ApplicationNative.Locals) :
    (program.atScratch scratch).Reading :=
  ⟨⟨reading.initialized.first, reading.initialized.last, reading.initialized.specRows, reading.initialized.specStart,
    reading.initialized.specSource, reading.initialized.specChecks, reading.initialized.stateRows, reading.initialized.stateOrder,
    reading.initialized.stateSource, reading.initialized.stateChecks, reading.initialized.evaluated⟩,
    reading.main, reading.installed⟩

theorem Program.Reading.scratch_observations (reading : program.Reading) (scratch : ApplicationNative.Locals) :
    (reading.atScratch scratch).checks = reading.checks ∧
      ∀ environment, (reading.atScratch scratch).observe environment = reading.observe environment := ⟨rfl, fun _ => rfl⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
