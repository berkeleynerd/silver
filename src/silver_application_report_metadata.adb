package body Silver_Application_Report_Metadata with SPARK_Mode => On is
   use type Functions.Metadata;
   use type Procedures.Metadata;

   function Position_At
     (Source : String; Unit : Units.Span; Line, Column : Natural) return Natural
   is
      Row, Col : Positive := 1;
   begin
      if Source'First /= 1 or else Source'Length > Units.Max_Source_Length
        or else Unit.After > Source'Length + 1 or else Line = 0 or else Column = 0
      then
         return 0;
      end if;
      for I in Unit.First .. Unit.After - 1 loop
         pragma Loop_Invariant (Row <= 1 + (I - Unit.First));
         pragma Loop_Invariant (Col <= 1 + 8 * (I - Unit.First));
         if Row = Line and then Col = Column
           and then not (Source (I) = ASCII.LF and then I > Unit.First and then Source (I - 1) = ASCII.CR)
         then
            return I;
         end if;
         case Source (I) is
            when ASCII.CR =>
               Row := Row + 1;
               Col := 1;
            when ASCII.LF =>
               if I = Unit.First or else Source (I - 1) /= ASCII.CR then
                  Row := Row + 1;
               end if;
               Col := 1;
            when ASCII.HT => Col := ((Col - 1) / 8 + 1) * 8 + 1;
            when others => Col := Col + 1;
         end case;
      end loop;
      return 0;
   end Position_At;

   function Function_Model
     (Info : Packages.Metadata; Count : Packages.Routine_Count_Type) return Functions.Metadata is
     (if Count = 0 then
        (Functions.Empty_Metadata with delta Parameter_Count => Info.Parameter_Count,
         Parameters => Function_Parameters (Info))
      elsif Info.Routines (Count).Kind = Packages.Function_Routine then
        Functions.Append
          (Function_Model (Info, Count - 1), Function_View (Info.Routines (Count)))
      else Function_Model (Info, Count - 1));

   function Procedure_Model
     (Info : Packages.Metadata; Count : Packages.Routine_Count_Type) return Procedures.Metadata is
     (if Count = 0 then
        (Procedures.Empty_Metadata with delta Parameter_Count => Info.Parameter_Count,
         Parameters => Procedure_Parameters (Info))
      elsif Info.Routines (Count).Kind = Packages.Procedure_Routine then
        Procedures.Append
          (Procedure_Model (Info, Count - 1), Procedure_View (Info.Routines (Count)))
      else Procedure_Model (Info, Count - 1));

   function Owned_Functions (Info : Packages.Metadata) return Functions.Metadata is
      Result : Functions.Metadata :=
        (Functions.Empty_Metadata with delta Parameter_Count => Info.Parameter_Count,
         Parameters => Function_Parameters (Info));
   begin
      for I in 1 .. Info.Routine_Count loop
         pragma Loop_Invariant (Result.Count < I);
         pragma Loop_Invariant (Static => Result = Function_Model (Info, I - 1));
         if Info.Routines (I).Kind = Packages.Function_Routine then
            Result := Functions.Append (Result, Function_View (Info.Routines (I)));
         end if;
      end loop;
      return Result;
   end Owned_Functions;

   function Owned_Procedures (Info : Packages.Metadata) return Procedures.Metadata is
      Result : Procedures.Metadata :=
        (Procedures.Empty_Metadata with delta Parameter_Count => Info.Parameter_Count,
         Parameters => Procedure_Parameters (Info));
   begin
      for I in 1 .. Info.Routine_Count loop
         pragma Loop_Invariant (Result.Count < I);
         pragma Loop_Invariant (Static => Result = Procedure_Model (Info, I - 1));
         if Info.Routines (I).Kind = Packages.Procedure_Routine then
            Result := Procedures.Append (Result, Procedure_View (Info.Routines (I)));
         end if;
      end loop;
      return Result;
   end Owned_Procedures;
end Silver_Application_Report_Metadata;
