   --  #705 research only. No executable changes or premises on Source.
   procedure Check_Export (Source : String)
     with Ghost => Static, Global => null,
       Post =>
         (if Source'Length not in 1 .. Max_Source_Length then not Accepts (Source))
         and then (if not Accepts (Source) then
           Local_Procedures (Source) = Procedures.Empty_Metadata)
         and then
           (if Read_Form (Source, Direct_Form).State.Position /= 0 then
               Accepts (Source) and then Local_Procedures (Source) =
                 Read_Form (Source, Direct_Form).State.Procedures
            elsif Read_Form (Source, Argument_Form).State.Position /= 0 then
               Accepts (Source) and then Local_Procedures (Source) =
                 Read_Form (Source, Argument_Form).State.Procedures
            else not Accepts (Source))
   is
   begin
      null;
   end Check_Export;
