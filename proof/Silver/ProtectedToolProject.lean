module

public import Silver.ProtectedToolSelection
public import Silver.IoSpecSource
public import Silver.IoBodySource
public import Silver.OutputLibcSpecSource
public import Silver.ArgumentsSpecSource
public import Silver.ArgumentsBodySource
public import Silver.RuntimeSpecSource
public import Silver.InputSpecSource
public import Silver.InputBodySource
public import Silver.InputLibcSpecSource
public meta import Silver.ProtectedToolLiterals

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver

/-- Values supplied by the installation and the private workspace. Command
prefixes and the checked six-character suffix retain their existing external
interpretation. No author-supplied path occurs in a command. -/
structure Host where
  alireExec : String
  imageGnatprove : String
  quotedRoot : String
  suffix : String

def Host.shellDirectory (host : Host) : String :=
  host.quotedRoot ++ "/program-" ++ host.suffix

def packageName (sources : ApplicationUnits.Bundle) (info : PackageBindings.Metadata) : String :=
  String.ofList (((text sources).slice info.nameFirst (info.nameAfter - 1)).bytes.map
    (fun byte => Char.ofNat (lowercase byte)))

def stem (name : String) : String := if name.length ≤ 64 then name else "pkg_unit"

def configurationChars : List Char := driver_chars% "ravenscar.adc"

def configurationName : String := String.ofList configurationChars

structure Locals where
  host : Host
  name : String
  selected : Bool

inductive Field
  | alire | prover | directory | packageName | packageStem | configurationName | lf

def Field.spelling : Field → List Char
  | .alire => (driver_chars% "Silver_Build.Alire_Exec")
  | .prover => (driver_chars% "Silver_Build.Image_Gnatprove")
  | .directory => (driver_chars% "Shell_Directory")
  | .packageName => (driver_chars% "Package_Name")
  | .packageStem => (driver_chars% "Package_Stem")
  | .configurationName => (driver_chars% "Configuration_Name")
  | .lf => (driver_chars% "LF")

def Field.eval (localValues : Locals) : Field → String
  | .alire => localValues.host.alireExec
  | .prover => localValues.host.imageGnatprove
  | .directory => localValues.host.shellDirectory
  | .packageName => localValues.name
  | .packageStem => stem localValues.name
  | .configurationName => Driver.configurationName
  | .lf => "\n"

/-- For the accepted packed route Compile receives Output_Mode = True and
Analysis.Accepted = True. The first disjunct also determines --no-inlining. -/
inductive Test | output | packageMode | inputMode | protectedMode | noInlining

def Test.spelling : Test → List Char
  | .output => (driver_chars% "Output_Mode")
  | .packageMode => (driver_chars% "Package_Mode")
  | .inputMode => (driver_chars% "Input_Mode")
  | .protectedMode => (driver_chars% "Protected_Mode")
  | .noInlining => (driver_chars% "Package_Mode or else Functions.Count > 0 or else Procedures.Count > 0")

def Test.eval (localValues : Locals) : Test → Bool
  | .protectedMode => localValues.selected
  | .inputMode => false
  | .output | .packageMode | .noInlining => true

/-- The only continuations in the four String expressions below. The
comments are part of the checked source, outside the literal values. -/
inductive Gap | space | line | inner | extra | naming

def Gap.render : Gap → List Char
  | .space => (driver_chars% " ")
  | .line => (driver_chars% "\n           ")
  | .inner => (driver_chars% "\n             ")
  | .extra => (driver_chars% "\n              ")
  | .naming =>
      (driver_chars% "\n           --  Admission establishes one library-level Main. Its explicit\n") ++
      (driver_chars% "           --  index bypasses GPR2's LF-only comment scan without changing\n") ++
      (driver_chars% "           --  the authoritative source (whose comments may end at CR).\n           ")

inductive Expr
  | raw (value : List Char)
  | get (field : Field)
  | cat (gap : Gap) (left right : Expr)
  | branch (test : Test) (line : Bool) (yes no : Expr)

/-- The same syntax drives both the package and interactive routes. The
latter selects no user package, protected object or local subprogram. -/
def Test.evalInput : Test → Bool
  | .output | .inputMode => true
  | .packageMode | .protectedMode | .noInlining => false

def Expr.interpret (localValues : Locals) (selectTest : Test → Bool) : Expr → String
  | .raw value => String.ofList value
  | .get field => field.eval localValues
  | .cat _ left right => left.interpret localValues selectTest ++ right.interpret localValues selectTest
  | .branch test _ yes no => if selectTest test then yes.interpret localValues selectTest
    else no.interpret localValues selectTest

def Expr.eval (localValues : Locals) : Expr → String :=
  Expr.interpret localValues (Test.eval localValues)

def Expr.interactive (host : Host) : Expr → String :=
  Expr.interpret ⟨host, "", false⟩ Test.evalInput

def quoted (s : List Char) : List Char :=
  ['"'] ++ s.flatMap (fun c => if c = '"' then ['"', '"'] else [c]) ++ ['"']

def Expr.render : Expr → List Char
  | .raw value => quoted value
  | .get field => field.spelling
  | .cat gap left right => left.render ++ (driver_chars% " &") ++ gap.render ++ right.render
  | .branch test line yes no =>
      (driver_chars% "(if ") ++ test.spelling ++ (driver_chars% " then") ++
        (if line then (if test matches .protectedMode then (driver_chars% "\n              ") else (driver_chars% "\n             ")) else (driver_chars% " ")) ++
        yes.render ++ (if line then (driver_chars% "\n            else ") else (driver_chars% " else ")) ++ no.render ++ [')']

local infixr:67 " +ᵢ " => Expr.cat Gap.space
local infixr:66 " +ₙ " => Expr.cat Gap.line

/-- This configuration preserves the Ada 2022 D.13 Ravenscar requirements.
The explicit partition limit retains the one-caller check. Without GNAT's
No_Entry_Queue shortcut, GNAT 16.1 selects the general entry wait loop. -/
def adc : Expr :=
  .raw (driver_chars% "pragma Profile (Jorvik);") +ᵢ .get .lf +ₙ
  .raw (driver_chars% "pragma Restrictions (Max_Entry_Queue_Length => 1);") +ᵢ .get .lf +ₙ
  .raw (driver_chars% "pragma Restrictions (Max_Protected_Entries => 1);") +ᵢ .get .lf +ₙ
  .raw (driver_chars% "pragma Restrictions (Simple_Barriers);") +ᵢ .get .lf +ₙ
  .raw (driver_chars% "pragma Restrictions (No_Implicit_Heap_Allocations);") +ᵢ .get .lf +ₙ
  .raw (driver_chars% "pragma Restrictions (No_Relative_Delay);") +ᵢ .get .lf +ₙ
  .raw (driver_chars% "pragma Restrictions (No_Dependence => Ada.Calendar);") +ᵢ .get .lf +ₙ
  .raw (driver_chars% "pragma Restrictions (No_Dependence => Ada.Synchronous_Barriers);") +ᵢ .get .lf +ₙ
  .raw (driver_chars% "pragma Partition_Elaboration_Policy (Sequential);") +ᵢ .get .lf

def builder : Expr :=
  .cat .extra (.raw (driver_chars% "   package Builder is") +ᵢ .get .lf)
    (.cat .extra (.raw (driver_chars% "      for Global_Configuration_Pragmas use \"") +ᵢ .get .configurationName +ᵢ
      .raw (driver_chars% "\";") +ᵢ .get .lf) (.raw (driver_chars% "   end Builder;") +ᵢ .get .lf))

def libraryBytes : List (List Char × String) :=
  [(driver_chars% "silver_io.ads", Source.ioSpec), (driver_chars% "silver_io.adb", Source.ioBody),
   (driver_chars% "silver_output_libc.ads", Source.outputLibcSpec), (driver_chars% "silver_arguments.ads", Source.argumentsSpec),
   (driver_chars% "silver_arguments.adb", Source.argumentsBody), (driver_chars% "silver_runtime.ads", Source.runtimeSpec)]

def runtime : List (String × String) := libraryBytes.map fun file => (String.ofList file.1, file.2)

def readerBytes : List (List Char × String) :=
  [(driver_chars% "silver_io-input.ads", Source.inputSpec), (driver_chars% "silver_io-input.adb", Source.inputBody),
   (driver_chars% "silver_input_libc.ads", Source.inputLibcSpec)]

def inputRuntime : List (String × String) :=
  (libraryBytes ++ readerBytes).map fun file => (String.ofList file.1, file.2)

def runtimeFiles (units : List (List Char × String)) : List Char :=
  List.intercalate [',', ' '] (units.map fun file => ['"'] ++ file.1 ++ ['"'])

def sourcesClause : Expr :=
  .branch .output true
    (.cat .inner (.raw (driver_chars% "   for Source_Files use (\"main.adb\", "))
      (.cat .inner (.branch .packageMode false
        (.raw (driver_chars% "\"") +ᵢ .get .packageStem +ᵢ .raw (driver_chars% ".ads\", \"") +ᵢ .get .packageStem +ᵢ .raw (driver_chars% ".adb\", ")) (.raw (driver_chars% "")))
        (.cat .inner (.raw (runtimeFiles libraryBytes))
          (.cat .inner (.branch .inputMode false (.raw ([',', ' '] ++ runtimeFiles readerBytes)) (.raw []))
            (.raw [')', ';'] +ᵢ .get .lf)))))
    (.raw (driver_chars% "   for Source_Files use (\"main.adb\");") +ᵢ .get .lf)

def naming : Expr :=
  .raw (driver_chars% "   package Naming is") +ᵢ .get .lf +ₙ
  .raw (driver_chars% "      for Body (\"Main\") use \"main.adb\" at 1;") +ᵢ .get .lf +ₙ
  .branch .packageMode true
    (.cat .inner
      (.raw (driver_chars% "      for Spec (\"") +ᵢ .get .packageName +ᵢ .raw (driver_chars% "\") use \"") +ᵢ .get .packageStem +ᵢ
        .raw (driver_chars% ".ads\" at 1;") +ᵢ .get .lf)
      (.raw (driver_chars% "      for Body (\"") +ᵢ .get .packageName +ᵢ .raw (driver_chars% "\") use \"") +ᵢ .get .packageStem +ᵢ
        .raw (driver_chars% ".adb\" at 1;") +ᵢ .get .lf)) (.raw (driver_chars% "")) +ₙ
  .raw (driver_chars% "   end Naming;") +ᵢ .get .lf

def projectSources : Expr :=
  .raw (driver_chars% "project Program is") +ᵢ .get .lf +ₙ
  .raw (driver_chars% "   for Languages use (\"Ada\");") +ᵢ .get .lf +ₙ
  .raw (driver_chars% "   for Source_Dirs use (\".\");") +ᵢ .get .lf +ₙ
  sourcesClause +ₙ
  .raw (driver_chars% "   for Main use (\"main.adb\");") +ᵢ .get .lf +ₙ
  .raw (driver_chars% "   for Object_Dir use \"obj\";") +ᵢ .get .lf +ₙ
  .raw (driver_chars% "   for Exec_Dir use \"bin\";") +ᵢ .get .lf

def compiler : Expr :=
  .raw (driver_chars% "   package Compiler is") +ᵢ .get .lf +ₙ
  .raw (driver_chars% "      for Default_Switches (\"Ada\") use (\"-gnat2022\", \"-gnata\", \"-gnato\");") +ᵢ .get .lf +ₙ
  .raw (driver_chars% "   end Compiler;") +ᵢ .get .lf +ₙ
  .raw (driver_chars% "end Program;") +ᵢ .get .lf

def gpr : Expr :=
  .cat .naming projectSources naming +ₙ
  .branch .protectedMode true builder (.raw (driver_chars% "")) +ₙ compiler

def proofCommand : Expr :=
  .get .alire +ᵢ .get .prover +ᵢ .raw (driver_chars% " -P ") +ᵢ .get .directory +ᵢ .raw (driver_chars% "/program.gpr") +ₙ
  .raw (driver_chars% " -U --mode=all --report=all") +ₙ
  .branch .output false (.raw (driver_chars% " --warnings=continue")) (.raw (driver_chars% " --warnings=error")) +ₙ
  .raw (driver_chars% " --checks-as-errors=on") +ₙ
  .raw (driver_chars% " --level=2 --prover=cvc5,z3,altergo --steps=100000 --timeout=0 --memlimit=1000 -j1") +ₙ
  .raw (driver_chars% " --no-loop-unrolling") +ₙ
  .branch .noInlining false (.raw (driver_chars% " --no-inlining")) (.raw (driver_chars% ""))

def buildCommand : Expr :=
  .get .alire +ᵢ .raw (driver_chars% "gprbuild -P ") +ᵢ .get .directory +ᵢ .raw (driver_chars% "/program.gpr -p -j1 -cargs:Ada -gnatdM")

def configurationText : String :=
  "pragma Profile (Jorvik);\n" ++
  "pragma Restrictions (Max_Entry_Queue_Length => 1);\n" ++
  "pragma Restrictions (Max_Protected_Entries => 1);\n" ++
  "pragma Restrictions (Simple_Barriers);\n" ++
  "pragma Restrictions (No_Implicit_Heap_Allocations);\n" ++
  "pragma Restrictions (No_Relative_Delay);\n" ++
  "pragma Restrictions (No_Dependence => Ada.Calendar);\n" ++
  "pragma Restrictions (No_Dependence => Ada.Synchronous_Barriers);\n" ++
  "pragma Partition_Elaboration_Policy (Sequential);\n"

def globalPragmas : String :=
  "   package Builder is\n      for Global_Configuration_Pragmas use \"ravenscar.adc\";\n   end Builder;\n"

theorem configuration_exact (localValues : Locals) : adc.eval localValues = configurationText := by
  change "pragma Profile (Jorvik);" ++ "\n" ++
    ("pragma Restrictions (Max_Entry_Queue_Length => 1);" ++ "\n" ++
    ("pragma Restrictions (Max_Protected_Entries => 1);" ++ "\n" ++
    ("pragma Restrictions (Simple_Barriers);" ++ "\n" ++
    ("pragma Restrictions (No_Implicit_Heap_Allocations);" ++ "\n" ++
    ("pragma Restrictions (No_Relative_Delay);" ++ "\n" ++
    ("pragma Restrictions (No_Dependence => Ada.Calendar);" ++ "\n" ++
    ("pragma Restrictions (No_Dependence => Ada.Synchronous_Barriers);" ++ "\n" ++
    ("pragma Partition_Elaboration_Policy (Sequential);" ++ "\n")))))))) = configurationText
  decide +kernel

theorem builder_exact (localValues : Locals) : builder.eval localValues = globalPragmas := by
  change ("   package Builder is" ++ "\n") ++
    (("      for Global_Configuration_Pragmas use \"" ++ ("ravenscar.adc" ++ ("\";" ++ "\n"))) ++
      ("   end Builder;" ++ "\n")) = globalPragmas
  decide +kernel

theorem gpr_exact (localValues : Locals) :
    gpr.eval localValues =
      (projectSources.eval localValues ++ naming.eval localValues) ++
        ((if localValues.selected then globalPragmas else "") ++ compiler.eval localValues) := by
  rw [← builder_exact localValues]
  rfl

/-- Every tool consumes this full value, including the actual raw unit
slices. The project and configuration are compiler inputs separate from Ada
author source. This representation deliberately exposes the evaluated
command text to the external relations. -/
structure Job where
  sources : ApplicationUnits.Bundle
  analysis : ApplicationAdmission.AnalysisResult
  specification : String × Source
  body : String × Source
  main : String × Source
  libraries : List (String × String)
  project : String × String
  configuration : Option (String × String)
  prove : String
  build : String

def select (host : Host) (sources : ApplicationUnits.Bundle) (analysis : ApplicationAdmission.AnalysisResult) : Job :=
  let name := packageName sources analysis.packageInfo
  let localValues : Locals := ⟨host, name, mode analysis⟩
  { sources, analysis
    specification := (stem name ++ ".ads", sources.unitSource .packageSpecification)
    body := (stem name ++ ".adb", sources.unitSource .packageBody)
    main := ("main.adb", sources.unitSource .mainBody)
    libraries := runtime
    project := ("program.gpr", gpr.eval localValues)
    configuration := if mode analysis then some (configurationName, adc.eval localValues) else none
    prove := proofCommand.eval localValues
    build := buildCommand.eval localValues }

variable {ctx : Context} {sources : ApplicationUnits.Bundle}

noncomputable def job (host : Host) (reading : Reading ctx sources) : Job :=
  select host sources (ctx.answer sources reading.represented)

theorem same_job (host : Host) (one two : Reading ctx sources) : job host one = job host two := rfl

theorem configuration_iff (host : Host) (reading : Reading ctx sources) :
    (job host reading).configuration = some ("ravenscar.adc", configurationText) ↔ Declared reading := by
  rw [← selected_iff]
  simp only [job, select, configuration_exact, show configurationName = "ravenscar.adc" from rfl]
  split <;> simp_all

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver
