with Silver_Application_Units;
with Silver_Function_Bindings;
with Silver_Procedure_Bindings;
with Silver_Package_Bindings;
with Silver_Names;
with Silver_Static_Tasks;

--  Source-derived report identities. These are views of admitted original
--  declarations, never identities inferred from the producer's report.
package Silver_Application_Report_Metadata with SPARK_Mode => On is
   package Packages renames Silver_Package_Bindings;
   package Functions renames Silver_Function_Bindings;
   package Procedures renames Silver_Procedure_Bindings;
   package Units renames Silver_Application_Units;
   use type Packages.Routine_Kind;
   use type Packages.Name_Span;
   use type Functions.Scalar_Kind;
   use type Functions.Metadata;
   use type Procedures.Metadata;
   use type Procedures.Parameter_Mode;

   type Report_Scope is (Main_Report, Package_Report);
   type Ceiling_Assessment is (Unresolved, Not_Required, Required);
   type Routine_Identity is record
      Name, Body_Range : Packages.Name_Span := Packages.No_Name;
      Kind : Packages.Routine_Kind := Packages.Procedure_Routine;
      May_Write : Packages.State_Set := Packages.Empty_State_Set;
      Has_Explicit_Output : Boolean := False;
      May_Output : Boolean := False;
      Acquires_Protected : Boolean := False;
      Direct_Callees : Packages.Routine_Set := Packages.Empty_Routine_Set;
   end record;
   type Routine_Array is array (Packages.Routine_Index) of Routine_Identity;
   type State_Names is array (Packages.State_Index) of Packages.Name_Span;
   type Context is record
      --  The driver supplies these selectors from the admitted physical unit.
      Direct_Uses, Owner_Direct_Uses : Silver_Names.Operation_Set := (others => True);
      IO_Loaded : Boolean := True;
      With_Input : Boolean := False;
      Enabled : Boolean := False;
      Scope : Report_Scope := Main_Report;
      Package_Name, Main_Name : Packages.Name_Span := Packages.No_Name;
      Protected_Object, Protected_Spec_End : Packages.Name_Span := Packages.No_Name;
      Protected_Routine_Count : Packages.Routine_Count_Type := 0;
      Protected_State_Count : Packages.State_Count_Type := 0;
      Main_Acquires_Protected : Boolean := False;
      Workers : Silver_Static_Tasks.Topology := Silver_Static_Tasks.Empty;
      Main_Direct_Callees : Packages.Routine_Set := Packages.Empty_Routine_Set;
      --  The caller supplies the independent retained locking closure for this
      --  proof invocation. It can be empty after ordinary-call elimination.
      Ceiling : Ceiling_Assessment := Not_Required;
      Integer_Initializers : State_Names := (others => Packages.No_Name);
      Source_Units : Units.Span_Array := (others => (1, 1));
      Routine_Count : Packages.Routine_Count_Type := 0;
      Routines : Routine_Array := (others => (others => <>));
      State_Count : Packages.State_Count_Type := 0;
      States : State_Names := (others => Packages.No_Name);
   end record;
   Empty_Context : constant Context := (others => <>);

   function Has_Explicit_Output
     (Info : Packages.Metadata; Item : Packages.Routine) return Boolean is
     (Item.Kind = Packages.Procedure_Routine
      and then Item.Count > 0 and then Item.Formal_First > 0
      and then Item.Formal_First <= Info.Parameter_Count
      and then Item.Count <= (Info.Parameter_Count - Item.Formal_First) + 1
      and then (for some I in Item.Formal_First .. (Item.Formal_First + Item.Count) - 1 =>
        Info.Parameters (I).Mode in Procedures.Output | Procedures.Input_Output))
     with Global => null;

   function View (Info : Packages.Metadata; Scope : Report_Scope) return Context is
     (Enabled => True, Scope => Scope,
      Direct_Uses => (if Scope = Package_Report then Info.Direct_Uses else (others => True)),
      Owner_Direct_Uses => (if Scope = Package_Report then Silver_Names.No_Operations else (others => True)),
      IO_Loaded => Scope = Main_Report or else Info.IO_Loaded,
      With_Input => False,
      Package_Name => (Info.Name_First, Info.Name_After), Main_Name => Info.Main_Name,
      Protected_Object => Info.Protected_Object, Protected_Spec_End => Info.Protected_Spec_End,
      Protected_Routine_Count => Info.Protected_Routine_Count,
      Protected_State_Count => Info.Protected_State_Count,
      Main_Acquires_Protected => Info.Main_Acquires_Protected,
      Workers => Silver_Static_Tasks.Empty,
      Main_Direct_Callees => Info.Main_Direct_Callees,
      Ceiling => (if Scope = Main_Report and then Info.Protected_Object /= Packages.No_Name then
                    Unresolved else Not_Required),
      Integer_Initializers => (for I in Packages.State_Index =>
        (if I <= Info.Protected_State_Count and then Info.States (I).Kind = Functions.Integer_Kind then
           (Info.States (I).Initializer_First, Info.States (I).Initializer_After)
         else Packages.No_Name)),
      Source_Units => Info.Units,
      Routine_Count => Info.Routine_Count,
      Routines => (for I in Packages.Routine_Index =>
        (Name => Info.Routines (I).Spec_Name,
         Body_Range => (Info.Routines (I).Body_First, Info.Routines (I).Body_After),
         Kind => Info.Routines (I).Kind,
         Acquires_Protected => Info.Routines (I).Acquires_Protected,
         Direct_Callees => Info.Routines (I).Direct_Callees,
         May_Write => Info.Routines (I).May_Write,
         May_Output => Silver_Names.May_Output (Info.Routines (I).Effects.Transitive_Uses),
         Has_Explicit_Output => Has_Explicit_Output (Info, Info.Routines (I)))),
      State_Count => Info.State_Count,
      States => (for I in Packages.State_Index => Info.States (I).Name))
     with Global => null;

   function For_Main (Info : Packages.Metadata) return Context is
     (View (Info, Main_Report)) with Global => null;
   function For_Package (Info : Packages.Metadata) return Context is
     (View (Info, Package_Report)) with Global => null;

   --  These predicates are total over all typed contexts, including empty and
   --  malformed metadata. Package admission supplies their stronger source facts.
   function Valid (Source : String; Item : Context) return Boolean is
     (not Item.Enabled or else
       (Source'First = 1 and then Source'Length in 1 .. Units.Max_Source_Length
        and then Item.Source_Units (Units.Package_Specification).First = 1
        and then Item.Source_Units (Units.Package_Specification).First <
          Item.Source_Units (Units.Package_Specification).After
        and then Item.Source_Units (Units.Package_Body).First =
          Item.Source_Units (Units.Package_Specification).After
        and then Item.Source_Units (Units.Package_Body).First <
          Item.Source_Units (Units.Package_Body).After
        and then Item.Source_Units (Units.Main_Body).First =
          Item.Source_Units (Units.Package_Body).After
        and then Item.Source_Units (Units.Main_Body).First <
          Item.Source_Units (Units.Main_Body).After
        and then Item.Source_Units (Units.Main_Body).After = Source'Length + 1
        and then Packages.Valid_Name (Source, Item.Package_Name)
        and then Packages.In_Unit
          (Item.Package_Name, Item.Source_Units (Units.Package_Specification))
        and then Item.Protected_Routine_Count <= Item.Routine_Count
        and then Item.Protected_State_Count <= Item.State_Count
        and then (if Item.Protected_Object = Packages.No_Name then
          Item.Protected_Spec_End = Packages.No_Name and then Item.Protected_Routine_Count = 0
          and then Item.Protected_State_Count = 0 and then not Item.Main_Acquires_Protected
          and then Item.Ceiling = Not_Required
         else
          Packages.Valid_Name (Source, Item.Protected_Object)
          and then Packages.In_Unit (Item.Protected_Object, Item.Source_Units (Units.Package_Specification))
          and then Packages.Valid_Name (Source, Item.Protected_Spec_End)
          and then Packages.In_Unit (Item.Protected_Spec_End, Item.Source_Units (Units.Package_Specification))
          and then Item.Protected_Object.After <= Item.Protected_Spec_End.First
          and then Item.Protected_Routine_Count > 0
          and then (if Item.Scope = Main_Report then
            Packages.Valid_Name (Source, Item.Main_Name)
            and then Packages.In_Unit (Item.Main_Name, Item.Source_Units (Units.Main_Body)))
          and then Item.Ceiling /= Unresolved
          and then (if Item.Ceiling = Required then
            Item.Scope = Main_Report and then Item.Main_Acquires_Protected))
        and then (for all I in 1 .. Item.Routine_Count =>
          Packages.Valid_Name (Source, Item.Routines (I).Name)
          and then Packages.In_Unit
            (Item.Routines (I).Name, Item.Source_Units (Units.Package_Specification))
          and then (if I <= Item.Protected_Routine_Count then
            Item.Routines (I).Name.First >= Item.Protected_Object.After
            and then Item.Routines (I).Name.After <= Item.Protected_Spec_End.First
           elsif Item.Protected_Object /= Packages.No_Name then
             Item.Routines (I).Name.First >= Item.Protected_Spec_End.After)
          and then (if I <= Item.Protected_Routine_Count then
            Packages.In_Unit (Item.Routines (I).Body_Range, Item.Source_Units (Units.Package_Body)))
          and then Packages.Within (Item.Routines (I).May_Write, Item.State_Count)
          and then (if Item.Routines (I).Kind = Packages.Function_Routine then
            (for all S in Packages.State_Index => not Item.Routines (I).May_Write (S))))
        and then (for all I in 1 .. Item.State_Count =>
          Packages.Valid_Name (Source, Item.States (I))
          and then Packages.In_Unit
            (Item.States (I), Item.Source_Units
              ((if I <= Item.Protected_State_Count then Units.Package_Specification else Units.Package_Body)))
          and then (if Item.Integer_Initializers (I) /= Packages.No_Name then
            I <= Item.Protected_State_Count
            and then Item.States (I).After <= Item.Integer_Initializers (I).First
            and then Item.Integer_Initializers (I).First < Item.Integer_Initializers (I).After
            and then Item.Integer_Initializers (I).After <= Item.Protected_Spec_End.First))))
     with Global => null;

   function Owns_Package (Item : Context) return Boolean is
     (Item.Enabled and then Item.Scope = Package_Report) with Global => null;

   function Owned_Views_Match
     (Item : Context; Owned_Functions : Functions.Metadata;
      Owned_Procedures : Procedures.Metadata) return Boolean is
     (not Owns_Package (Item) or else
       (Owned_Functions.Count + Owned_Procedures.Count = Item.Routine_Count
        and then (for all R in 1 .. Item.Routine_Count =>
          (if Item.Routines (R).Kind = Packages.Function_Routine then
            (for some F in 1 .. Owned_Functions.Count =>
              Owned_Functions.Items (F).First = Item.Routines (R).Name.First
              and then Owned_Functions.Items (F).After = Item.Routines (R).Name.After)
           else (for some P in 1 .. Owned_Procedures.Count =>
              Owned_Procedures.Items (P).First = Item.Routines (R).Name.First
              and then Owned_Procedures.Items (P).After = Item.Routines (R).Name.After)))))
     with Global => null;

   function Owner_Name (Source : String; Item : Context) return String is
     (if not Owns_Package (Item) then "Main"
      elsif Packages.Valid_Name (Source, Item.Package_Name) then
        Source (Item.Package_Name.First .. Item.Package_Name.After - 1)
      else "") with Global => null;

   function In_Protected_Spec (Item : Context; Position : Natural) return Boolean is
     (Item.Enabled and then Item.Protected_Object /= Packages.No_Name
      and then Position >= Item.Protected_Object.After and then Position < Item.Protected_Spec_End.First)
     with Global => null;

   function Protected_Name (Source : String; Item : Context) return String is
     (if Item.Enabled and then Packages.Valid_Name (Source, Item.Package_Name)
        and then Packages.Valid_Name (Source, Item.Protected_Object) then
         Source (Item.Package_Name.First .. Item.Package_Name.After - 1) & "." &
         Source (Item.Protected_Object.First .. Item.Protected_Object.After - 1)
      else "") with Global => null;

   function Routine_Prefix
     (Source : String; Item : Context; Position : Natural; Imported : Boolean := False) return String is
     (if (Imported or else Owns_Package (Item)) and then In_Protected_Spec (Item, Position) then
        Protected_Name (Source, Item)
      elsif Imported and then Packages.Valid_Name (Source, Item.Package_Name) then
        Source (Item.Package_Name.First .. Item.Package_Name.After - 1)
      else Owner_Name (Source, Item)) with Global => null;

   --  GNAT counts ASCII tabs at eight-column stops, CRLF as one physical
   --  newline, and standalone CR or LF as a newline. The result is an offset
   --  in the complete source pool; zero denotes a nonexistent point.
   function Position_At
     (Source : String; Unit : Units.Span; Line, Column : Natural) return Natural
     with Global => null,
       Post => Position_At'Result = 0 or else
         (Position_At'Result in Unit.First .. Unit.After - 1
          and then Position_At'Result in Source'Range);

   function Fold (C : Character) return Character is
     (if C in 'A' .. 'Z' then Character'Val (Character'Pos (C) + 32) else C)
     with Global => null;
   function Folded (Text : String) return String is
     (for I in Text'Range => Fold (Text (I)))
     with Global => null,
       Post => Folded'Result'First = Text'First
         and then Folded'Result'Last = Text'Last
         and then (for all I in Text'Range => Folded'Result (I) = Fold (Text (I)));

   --  GNAT derives object, log and indexed report names from the physical
   --  stem. A fresh workspace holds exactly one package besides Main and
   --  the fixed runtime units. Its alias cannot collide with those units.
   Max_Package_Stem_Length : constant := 64;
   function Package_Stem (Lowercase_Name : String) return String is
     (if Lowercase_Name'Length <= Max_Package_Stem_Length then Lowercase_Name else "pkg_unit")
     with Global => null;

   function Package_File
     (Source : String; Item : Context; Body_File : Boolean := False) return String is
     (if Item.Enabled and then Packages.Valid_Name (Source, Item.Package_Name) then
        Package_Stem (Folded (Source (Item.Package_Name.First .. Item.Package_Name.After - 1))) &
          (if Body_File then ".adb" else ".ads")
      else "") with Global => null;
   function Declaration_File (Source : String; Item : Context) return String is
     (if Owns_Package (Item) then Package_File (Source, Item) else "main.adb")
     with Global => null;
   function Implementation_File (Source : String; Item : Context) return String is
     (if Owns_Package (Item) then Package_File (Source, Item, True) else "main.adb")
     with Global => null;

   --  Preserve the explicit formal pool and its slice indices. The reports
   --  need no implicit global captures or array/type-name interpretation.
   function Function_Parameters (Info : Packages.Metadata) return Functions.Formal_Array is
     (for I in Functions.Formal_Index =>
       (First => Info.Parameters (I).Spec_Name.First,
        After => Info.Parameters (I).Spec_Name.After,
        Kind => Info.Parameters (I).Kind,
        Bounds => Info.Parameters (I).Bounds, Type_Id => 0))
     with Global => null;
   function Procedure_Parameters (Info : Packages.Metadata) return Procedures.Formal_Array is
     (for I in Procedures.Formal_Index =>
       (First => Info.Parameters (I).Spec_Name.First,
        After => Info.Parameters (I).Spec_Name.After,
        Kind => Info.Parameters (I).Kind,
        Bounds => Info.Parameters (I).Bounds, Type_Id => 0,
        Mode => Info.Parameters (I).Mode))
     with Global => null;
   function Function_View (Item : Packages.Routine) return Functions.Signature is
     (First => Item.Spec_Name.First, After => Item.Spec_Name.After,
      Formal_First => Item.Formal_First, Count => Item.Count,
      Result_Kind => Item.Result_Kind, Result_Bounds => Item.Result_Bounds)
     with Global => null;
   function Procedure_View (Item : Packages.Routine) return Procedures.Signature is
     (First => Item.Spec_Name.First, After => Item.Spec_Name.After,
      Formal_First => Item.Formal_First, Count => Item.Count, Effects => Item.Effects)
     with Global => null;

   function Function_Model
     (Info : Packages.Metadata; Count : Packages.Routine_Count_Type) return Functions.Metadata
     with Ghost => Static, Global => null, Pre => Count <= Info.Routine_Count,
       Post => Function_Model'Result.Count <= Count,
       Subprogram_Variant => (Decreases => Count);
   function Procedure_Model
     (Info : Packages.Metadata; Count : Packages.Routine_Count_Type) return Procedures.Metadata
     with Ghost => Static, Global => null, Pre => Count <= Info.Routine_Count,
       Post => Procedure_Model'Result.Count <= Count,
       Subprogram_Variant => (Decreases => Count);

   function Owned_Functions (Info : Packages.Metadata) return Functions.Metadata
     with Global => null,
       Post => (Runtime => Owned_Functions'Result.Count <= Info.Routine_Count,
         Static => Owned_Functions'Result = Function_Model (Info, Info.Routine_Count));
   function Owned_Procedures (Info : Packages.Metadata) return Procedures.Metadata
     with Global => null,
       Post => (Runtime => Owned_Procedures'Result.Count <= Info.Routine_Count,
         Static => Owned_Procedures'Result = Procedure_Model (Info, Info.Routine_Count));
end Silver_Application_Report_Metadata;
