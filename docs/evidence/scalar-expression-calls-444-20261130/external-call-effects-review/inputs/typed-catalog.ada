   type Caller_Role is (No_User_Calls, Main_Unit, Closed_Local, Package_Routine);
   type Formal_Names is array (Positive range <>) of Packages.Name_Span;
   --  Construct this immutable view at body entry. Nested expressions and
   --  statement loops share the selected definition prefixes and formal names.
   type Function_Catalog (Formal_Count : Functions.Formal_Count) is record
      Role : Caller_Role;
      Locals : Functions.Metadata;
      Library_Info : Packages.Metadata;
      Type_Names : Subtype_Environment;
      Formals : Formal_Names (1 .. Formal_Count);
   end record;
   No_Functions : constant Function_Catalog (0) :=
     (Formal_Count => 0, Role => No_User_Calls, Locals => Functions.Empty_Metadata,
      Library_Info => Packages.Empty_Metadata, Type_Names => Empty_Subtypes,
      Formals => (others => Packages.No_Name));

   function Valid_Function_Catalog (Text : String; Catalog : Function_Catalog) return Boolean is
     (Functions.Valid_Metadata (Text, Catalog.Locals) and then Valid_Subtypes (Text, Catalog.Type_Names)
      and then Catalog.Library_Info.Completed <= Catalog.Library_Info.Routine_Count)
     with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length;

   type Function_Origin is (No_Function, Local_Function, Library_Function);
   type Function_Head (Origin : Function_Origin := No_Function) is record
      After : Literal_Position;
      case Origin is
         when No_Function => null;
         when Local_Function => Local_Id : Functions.Function_Index;
         when Library_Function => Library_Id : Packages.Routine_Index;
      end case;
   end record;
   No_Function_Head : constant Function_Head := (No_Function, 0);

   function Head_Hidden
     (Text : String; Context : Body_Context; Catalog : Function_Catalog;
      Name, Extra_Mask : Packages.Name_Span) return Boolean is
     (not Packages.Valid_Name (Text, Name)
      or else Packages.Same_Name (Text, Name, (Context.Mask_First, Context.Mask_After))
      or else Packages.Same_Name (Text, Name, Extra_Mask)
      or else Lookup_Name (Text, Context.Names, Name.First, Name.After) /= 0
      or else Scalar_Expressions.Lookup (Text, Context.Scalar_Names, Name.First, Name.After) /= 0
      or else Lookup_Boolean (Text, Context.Boolean_Names, Name.First, Name.After) /= 0
      or else Array_Bindings.Lookup (Text, Context.Array_Names, Name.First, Name.After) /= 0
      or else Array_Bindings.Lookup_Type (Text, Context.Array_Names.Types, Name.First, Name.After) /= 0
      or else Lookup_Subtype (Text, Catalog.Type_Names, Name.First, Name.After) /= 0
      or else (for some Formal of Catalog.Formals => Packages.Same_Name (Text, Name, Formal)))
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog);

   function Resolve_Function
     (Text : String; Context : Body_Context; Catalog : Function_Catalog;
      Position : Literal_Position; Extra_Mask : Packages.Name_Span) return Function_Head
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1
         and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog),
       Post => (if Resolve_Function'Result.Origin = No_Function then Resolve_Function'Result.After = 0
         else Resolve_Function'Result.After in Position + 1 .. Text'Last + 1
           and then (case Resolve_Function'Result.Origin is
             when Local_Function => Resolve_Function'Result.Local_Id <= Catalog.Locals.Count,
             when Library_Function => Resolve_Function'Result.Library_Id <= Catalog.Library_Info.Completed
               and then Catalog.Library_Info.Routines (Resolve_Function'Result.Library_Id).Kind = Packages.Function_Routine,
             when No_Function => False));
   function Resolve_Function
     (Text : String; Context : Body_Context; Catalog : Function_Catalog;
      Position : Literal_Position; Extra_Mask : Packages.Name_Span) return Function_Head is
      Reference : constant Scalar_Expressions.Name_Reference :=
        Scalar_Expressions.Read_Reference (Text, Position);
      Name : constant Packages.Name_Span := (Reference.First, Reference.After);
      Qualifier : constant Packages.Name_Span := (Reference.Qualifier_First, Reference.Qualifier_After);
      Local : Functions.Function_Count;
      Library : Packages.Routine_Count_Type;
   begin
      if Reference.After = 0 or else Catalog.Role = No_User_Calls then return No_Function_Head; end if;
      if Reference.Qualifier_First = 0 then
         if Head_Hidden (Text, Context, Catalog, Name, Extra_Mask) then return No_Function_Head; end if;
         if Catalog.Role in Main_Unit | Closed_Local then
            Local := Functions.Lookup (Text, Catalog.Locals, Name.First, Name.After);
            return (if Local = 0 then No_Function_Head else (Local_Function, Reference.After, Local));
         end if;
      elsif Catalog.Role /= Main_Unit or else not Packages.Same_Name
        (Text, Qualifier, (Catalog.Library_Info.Name_First, Catalog.Library_Info.Name_After))
        or else Head_Hidden (Text, Context, Catalog, Qualifier, Extra_Mask)
      then return No_Function_Head;
      end if;
      Library := Packages.Lookup_Routine (Text, Catalog.Library_Info, Name);
      if Library = 0 or else Catalog.Library_Info.Routines (Library).Kind /= Packages.Function_Routine then
         return No_Function_Head;
      end if;
      return (Library_Function, Reference.After, Library);
   end Resolve_Function;

   function Valid_Function_Head (Catalog : Function_Catalog; Head : Function_Head) return Boolean is
     (case Head.Origin is
         when Local_Function => Head.Local_Id <= Catalog.Locals.Count,
         when Library_Function => Head.Library_Id <= Catalog.Library_Info.Completed
           and then Catalog.Library_Info.Routines (Head.Library_Id).Kind = Packages.Function_Routine,
         when No_Function => False);

   function Function_Signature (Catalog : Function_Catalog; Head : Function_Head) return Functions.Signature is
     (case Head.Origin is
        when No_Function => Functions.Empty_Signature,
        when Local_Function => Catalog.Locals.Items (Head.Local_Id),
        when Library_Function =>
          (declare Item : constant Packages.Routine := Catalog.Library_Info.Routines (Head.Library_Id);
           begin (Item.Spec_Name.First, Item.Spec_Name.After, Item.Formal_First, Item.Count,
                  Item.Result_Kind, Item.Result_Bounds)))
     with Global => null, Pre => Valid_Function_Head (Catalog, Head);

   function Input_Limit (Catalog : Function_Catalog; Head : Function_Head) return Functions.Formal_Count is
     (if Head.Origin = Local_Function then Catalog.Locals.Parameter_Count else Catalog.Library_Info.Parameter_Count)
     with Global => null, Pre => Valid_Function_Head (Catalog, Head);

   function Function_Input
     (Catalog : Function_Catalog; Head : Function_Head; Slot : Functions.Formal_Index) return Functions.Formal is
     (if Head.Origin = Local_Function then Catalog.Locals.Parameters (Slot) else
       (declare Item : constant Packages.Formal := Catalog.Library_Info.Parameters (Slot);
        begin (Item.Spec_Name.First, Item.Spec_Name.After, Item.Kind, Item.Bounds, 0)))
     with Global => null,
       Pre => Valid_Function_Head (Catalog, Head) and then Slot <= Input_Limit (Catalog, Head);

   function Library_Inputs_Valid
     (Catalog : Function_Catalog; First, Last : Functions.Formal_Index) return Boolean is
     (for all Index in First .. Last => Catalog.Library_Info.Parameters (Index).Mode = Procedures.Input)
     with Global => null, Pre => First <= Last and then Last <= Catalog.Library_Info.Parameter_Count;

   --  Select a formal by its declaration spelling; the surrounding operand
   --  reader checks object visibility only in the resulting payload.
   function Input_Association
     (Text : String; Position : Literal_Position; Catalog : Function_Catalog; Head : Function_Head;
      First, Last, Ordinal : Functions.Formal_Index; Named : Boolean) return Actual_Association
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length
         and then Position <= Text'Last + 1 and then Valid_Function_Catalog (Text, Catalog)
         and then Valid_Function_Head (Catalog, Head)
         and then First <= Ordinal and then Ordinal <= Last and then Last <= Input_Limit (Catalog, Head),
       Post => Input_Association'Result.Payload_First <= Text'Last + 1
         and then (Input_Association'Result.Formal = 0
           or else (Input_Association'Result.Formal in First .. Last
             and then Input_Association'Result.Payload_First >= Position));
   function Input_Association
     (Text : String; Position : Literal_Position; Catalog : Function_Catalog; Head : Function_Head;
      First, Last, Ordinal : Functions.Formal_Index; Named : Boolean) return Actual_Association is
      Start : constant Literal_Position := Skip_At (Text, Position);
      After : constant Literal_Position := Name_After (Text, Start);
      Payload : constant Literal_Position := Take_Token (Text, After, Arrow);
   begin
      if Head.Origin = Local_Function then
         return Function_Association (Text, Position, Catalog.Locals, First, Last, Ordinal, Named);
      elsif Position = 0 then return Invalid_Association;
      elsif Payload = 0 then return (if Named then Invalid_Association else (Ordinal, Position, False));
      end if;
      for Slot in First .. Last loop
         if Packages.Same_Name (Text, Catalog.Library_Info.Parameters (Slot).Spec_Name, (Start, After)) then
            return (Slot, Payload, True);
         end if;
      end loop;
      return Invalid_Association;
   end Input_Association;

   type Watched_Object is record
      Definition : Packages.Name_Span;
      Kind : Functions.Scalar_Kind;
   end record;
   No_Watched_Object : constant Watched_Object := (Packages.No_Name, Functions.Integer_Kind);

   --  Shadowing is decided by declaration identity after lexical lookup.
   function Private_State_Of
     (Text : String; Info : Packages.Metadata; Object : Watched_Object) return Packages.State_Id is
     (if Object.Definition.First = 0 then 0 else
       (declare State : constant Packages.State_Id := Packages.Lookup_State (Text, Info, Object.Definition);
        begin (if State /= 0 and then Info.States (State).Name = Object.Definition
          and then Info.States (State).Kind = Object.Kind then State else 0)))
     with Global => null,
       Post => Private_State_Of'Result <= Info.State_Count and then
         (if Private_State_Of'Result /= 0 then Object.Definition.First /= 0
           and then Info.States (Private_State_Of'Result).Name = Object.Definition
           and then Info.States (Private_State_Of'Result).Kind = Object.Kind);

   function Callee_Reads
     (Text : String; Info : Packages.Metadata; Watch : Watched_Object; May_Read : Packages.State_Set)
      return Scalar_Expressions.Read_Effect is
     (declare State : constant Packages.State_Id := Private_State_Of (Text, Info, Watch);
      begin (May_Read, State /= 0 and then May_Read (State)))
     with Global => null;

   function Object_Read
     (Text : String; Catalog : Function_Catalog; Watch : Watched_Object;
      Definition : Packages.Name_Span; Kind : Functions.Scalar_Kind; Qualified : Boolean)
      return Scalar_Expressions.Read_Effect
     with Global => null,
       Post => Packages.Within (Object_Read'Result.State_Reads, Catalog.Library_Info.State_Count)
         and then Object_Read'Result.Watched_Object =
           (not Qualified and then Definition.First /= 0 and then Watch = (Definition, Kind));
   function Object_Read
     (Text : String; Catalog : Function_Catalog; Watch : Watched_Object;
      Definition : Packages.Name_Span; Kind : Functions.Scalar_Kind; Qualified : Boolean)
      return Scalar_Expressions.Read_Effect is
      Result : Scalar_Expressions.Read_Effect := Scalar_Expressions.No_Reads;
      Object : constant Watched_Object := (Definition, Kind);
      State : Packages.State_Id;
   begin
      if Qualified or else Definition.First = 0 then return Result; end if;
      Result.Watched_Object := Watch = Object;
      State := Private_State_Of (Text, Catalog.Library_Info, Object);
      if State /= 0 then Result.State_Reads (State) := True; end if;
      return Result;
   end Object_Read;
