module

public import Silver.StaticTaskGraph
public meta import Silver.ProtectedToolLiterals

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks

/-- The same two worker fields feed the identifier builder and the
pre-file checks. A report uses W for the worker instead of Item. -/
def Graph.WorkerName.field : Graph.WorkerName → List Char
  | .declaration => driver_chars% "Declaration"
  | .operation => driver_chars% "Operation_Name"

def Graph.WorkerName.render (name : Graph.WorkerName) := driver_chars% "Item." ++ name.field

namespace Bounds

inductive Side | evidence | report

def Side.context : Side → List Char
  | .evidence => driver_chars% "Info."
  | .report => driver_chars% "Item."

def Side.worker : Side → List Char
  | .evidence => driver_chars% "Item."
  | .report => driver_chars% "W."

def Side.units : Side → List Char
  | .evidence => driver_chars% "Info.Units"
  | .report => driver_chars% "Item.Source_Units"

def Side.selected : Side → List Char
  | .evidence => driver_chars% "Info.Routines (Item.Target).Spec_Name"
  | .report => driver_chars% "Item.Routines (W.Target).Name"

inductive Field
  | graph (name : Graph.WorkerName)
  | completion | closing | objectName

def Field.render : Field → List Char
  | .graph name => name.field
  | .completion => driver_chars% "Completion"
  | .closing => driver_chars% "Closing"
  | .objectName => driver_chars% "Object_Name"

inductive Site | localName (field : Field) | specEnd | singleton | selected

def Site.render (side : Side) : Site → List Char
  | .localName field => side.worker ++ field.render
  | .specEnd => side.context ++ driver_chars% "Protected_Spec_End"
  | .singleton => side.context ++ driver_chars% "Protected_Object"
  | .selected => side.selected

def unitName : ApplicationUnits.UnitKind → List Char
  | .packageSpecification => driver_chars% "Units.Package_Specification"
  | .packageBody => driver_chars% "Units.Package_Body"
  | .mainBody => driver_chars% "Units.Main_Body"

inductive Guard
  | inUnit (site : Site) (part : ApplicationUnits.UnitKind)
  | same (left right : Site)
  | follows (later earlier : Site)
  | precedes (earlier later : Site)
  | target

def Guard.render (side : Side) : Guard → List Char
  | .inUnit site part =>
    driver_chars% "Packages.In_Unit (" ++ site.render side ++ driver_chars% ", " ++
      side.units ++ driver_chars% " (" ++ unitName part ++ driver_chars% "))"
  | .same left right =>
    driver_chars% "Packages.Same_Name (Source, " ++ left.render side ++
      driver_chars% ", " ++ right.render side ++ [')']
  | .follows later earlier =>
    later.render side ++ driver_chars% ".First >= " ++ earlier.render side ++ driver_chars% ".After"
  | .precedes earlier later =>
    earlier.render side ++ driver_chars% ".After <= " ++ later.render side ++ driver_chars% ".First"
  | .target => side.worker ++ driver_chars% "Target in 1 .. " ++
    side.context ++ driver_chars% "Protected_Routine_Count"

def declaration := Site.localName (.graph .declaration)
def completion := Site.localName .completion
def closing := Site.localName .closing
def objectName := Site.localName .objectName
def operation := Site.localName (.graph .operation)

def boundChecks : List Guard :=
  [.inUnit declaration .packageSpecification, .inUnit completion .packageBody,
   .inUnit closing .packageBody, .inUnit objectName .packageBody, .inUnit operation .packageBody,
   .same completion declaration, .same closing declaration, .same objectName .singleton,
   .target, .same operation .selected]

def validChecks : List Guard :=
  [.target, .inUnit declaration .packageSpecification, .follows declaration .specEnd,
   .inUnit completion .packageBody, .precedes completion objectName, .precedes objectName operation,
   .precedes operation closing, .inUnit closing .packageBody, .same declaration completion,
   .same declaration closing, .same objectName .singleton, .same operation .selected]

def join {α : Type} (separator : List Char) (render : α → List Char) (checks : List α) :=
  ((checks.map render).intersperse separator).flatten

def workerLine := driver_chars% "\n      and then "

inductive Count | workers | states | protectedStates | routines | protectedRoutines

def Count.render (side : Side) : Count → List Char
  | .workers => match side with
    | .evidence => driver_chars% "Workers.Count"
    | .report => driver_chars% "Item.Workers.Count"
  | .states => side.context ++ driver_chars% "State_Count"
  | .protectedStates => side.context ++ driver_chars% "Protected_State_Count"
  | .routines => side.context ++ driver_chars% "Routine_Count"
  | .protectedRoutines => side.context ++ driver_chars% "Protected_Routine_Count"

inductive Size
  | equal (lhs rhs : Count)
  | nonempty (field : Count)
  | within (field upper : Count)

def Size.render (side : Side) : Size → List Char
  | .equal lhs rhs => lhs.render side ++ driver_chars% " = " ++ rhs.render side
  | .nonempty field => field.render side ++ driver_chars% " > 0"
  | .within field upper => field.render side ++ driver_chars% " in 1 .. " ++ upper.render side

inductive Bound
  | metadata | empty
  | state (balance nonempty : Size)
  | count (test : Size)
  | main | workers | covered

def Bound.render : Bound → List Char
  | .metadata => driver_chars% "Packages.Complete_Metadata (Source, Info) and then Packages.Has_Main_Declaration (Source, Info)"
  | .empty => driver_chars% "Info.Export_Count = 0 and then Info.Parameter_Count = 0"
  | .state balance nonempty => balance.render .evidence ++ driver_chars% " and then " ++ nonempty.render .evidence
  | .count test => test.render .evidence
  | .main => driver_chars% "not Info.Main_Acquires_Protected and then Info.Main_Direct_Callees = Packages.Empty_Routine_Set"
  | .workers => driver_chars% "(for all I in 1 .. Workers.Count => Bound_Worker (Source, Info, Workers.Items (I)))"
  | .covered => driver_chars% r###"(for all R in 1 .. Info.Routine_Count =>
        Info.Routines (R).Kind = Packages.Procedure_Routine and then Info.Routines (R).Count = 0
        and then (for some I in 1 .. Workers.Count => Workers.Items (I).Target = R))"###

structure Evidence where
  worker : List Guard
  inventory : List Bound

def evidence : Evidence :=
  ⟨boundChecks, [.metadata, .empty, .state (.equal .states .protectedStates) (.nonempty .states),
    .count (.equal .routines .protectedRoutines), .count (.within .routines .workers),
    .main, .workers, .covered]⟩

def Evidence.render (p : Evidence) : List Char :=
  driver_chars% r###"   function Bound_Worker
     (Source : String; Info : Packages.Metadata; Item : Tasks.Worker) return Boolean is
     ("### ++ join workerLine (Guard.render .evidence) p.worker ++
  driver_chars% r###")
     with Global => null;

   function Bound_Inventory
     (Source : String; Info : Packages.Metadata; Workers : Tasks.Topology) return Boolean is
     ("### ++ join workerLine Bound.render p.inventory ++
  driver_chars% r###")
     with Global => null;"###

inductive Pair
  | ordered (first second : Field)
  | distinct (first second : Field)

def firstWorker (field : Field) := driver_chars% "Item.Workers.Items (1)." ++ field.render
def secondWorker (field : Field) := driver_chars% "Item.Workers.Items (2)." ++ field.render

def Pair.render : Pair → List Char
  | .ordered first second =>
    firstWorker first ++ driver_chars% ".After <= " ++ secondWorker second ++ driver_chars% ".First"
  | .distinct first second =>
    driver_chars% "not Packages.Same_Name\n              (Source, " ++ firstWorker first ++
      driver_chars% ", " ++ secondWorker second ++ [')']

inductive Signature | first | after | count | effects

def Signature.render : Signature → List Char
  | .first => driver_chars% "Procedures.Items (I).First = Item.Routines (I).Name.First"
  | .after => driver_chars% "Procedures.Items (I).After = Item.Routines (I).Name.After"
  | .count => driver_chars% "Procedures.Items (I).Count = 0"
  | .effects => driver_chars% "Procedures.Items (I).Effects.Direct_Uses = Silver_Names.No_Operations"

inductive Row
  | procedure | unlocked | quiet | isolated | targeted
  | owned (checks : List Signature)

def Row.render : Row → List Char
  | .procedure => driver_chars% "Item.Routines (I).Kind = Packages.Procedure_Routine"
  | .unlocked => driver_chars% "not Item.Routines (I).Acquires_Protected"
  | .quiet => driver_chars% "not Item.Routines (I).May_Output"
  | .isolated => driver_chars% "Item.Routines (I).Direct_Callees = Packages.Empty_Routine_Set"
  | .targeted => driver_chars% "(for some J in 1 .. Item.Workers.Count => Item.Workers.Items (J).Target = I)"
  | .owned checks => driver_chars% "(if Metadata.Owns_Package (Item) then\n              " ++
    join (driver_chars% "\n              and then ") Signature.render checks ++ [')']

inductive Valid
  | enabled
  | count (test : Size)
  | unlocked | callees | ceiling | io | unitUses | ownerUses
  | functions | parameters | procedures | workers
  | pair (checks : List Pair)
  | rows (checks : List Row)

def Valid.render : Valid → List Char
  | .enabled => driver_chars% "Item.Enabled and then Item.Protected_Object /= Packages.No_Name"
  | .count test => test.render .report
  | .unlocked => driver_chars% "not Item.Main_Acquires_Protected"
  | .callees => driver_chars% "Item.Main_Direct_Callees = Packages.Empty_Routine_Set"
  | .ceiling => driver_chars% "Item.Ceiling = Metadata.Not_Required"
  | .io => driver_chars% "not Item.IO_Loaded"
  | .unitUses => driver_chars% "Item.Direct_Uses = Silver_Names.No_Operations"
  | .ownerUses => driver_chars% "Item.Owner_Direct_Uses = Silver_Names.No_Operations"
  | .functions => driver_chars% "Functions.Count = 0 and then Functions.Parameter_Count = 0"
  | .parameters => driver_chars% "Procedures.Parameter_Count = 0"
  | .procedures => driver_chars% "Procedures.Count = (if Metadata.Owns_Package (Item) then Item.Routine_Count else 0)"
  | .workers => driver_chars% r###"(for all I in 1 .. Item.Workers.Count =>
           Valid_Worker (Source, Item, Item.Workers.Items (I)))"###
  | .pair checks => driver_chars% "(if Item.Workers.Count = 2 then\n            " ++
    join (driver_chars% "\n            and then ") Pair.render checks ++ [')']
  | .rows checks => driver_chars% "(for all I in 1 .. Item.Routine_Count =>\n           " ++
    join (driver_chars% "\n           and then ") Row.render checks ++ [')']

structure Report where
  worker : List Guard
  bypass : Count
  active : List Valid

def report : Report :=
  ⟨validChecks, .workers, [.enabled, .count (.within .protectedRoutines .workers),
    .count (.equal .protectedRoutines .routines), .count (.equal .protectedStates .states),
    .unlocked, .callees, .ceiling, .io, .unitUses, .ownerUses, .functions, .parameters, .procedures,
    .workers, .pair [.ordered (.graph .declaration) (.graph .declaration), .ordered .closing .completion,
      .distinct (.graph .declaration) (.graph .declaration)],
    .rows [.procedure, .unlocked, .quiet, .isolated, .targeted, .owned [.first, .after, .count, .effects]]]⟩

def Report.render (p : Report) : List Char :=
  driver_chars% r###"   function Valid_Worker
     (Source : String; Item : Context; W : Tasks.Worker) return Boolean is
     ("### ++ join workerLine (Guard.render .report) p.worker ++
  driver_chars% r###")
     with Global => null;

   function Valid
     (Source : String; Item : Context; Functions : Metadata.Functions.Metadata;
      Procedures : Metadata.Procedures.Metadata) return Boolean is
     ("### ++ p.bypass.render .report ++ driver_chars% " = 0 or else\n        (" ++
    join (driver_chars% "\n         and then ") Valid.render p.active ++ driver_chars% "));"

end Bounds
end Silver.Packages.ProtectedObjects.StaticTasks
