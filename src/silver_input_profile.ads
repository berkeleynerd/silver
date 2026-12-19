--  Finite sequential Main with direct calls to Silver_IO.Input.Read_Line.
--  An accepted body always contains a syntactic read. Output is optional.
package Silver_Input_Profile with SPARK_Mode => On is
   Buffer_Length : constant Positive := 64;

   type Analysis_Result is record
      Accepted, Uses_Output : Boolean := False;
   end record;
   Invalid_Analysis : constant Analysis_Result := (others => False);

   function Analyze_Model (Source : String) return Analysis_Result
     with Ghost => Static, Global => null;
   function Is_Member (Source : String) return Boolean is
     (Analyze_Model (Source).Accepted)
     with Ghost => Static, Global => null;

   function Analyze (Source : String) return Analysis_Result
     with Global => null,
       Post => (Static => Analyze'Result = Analyze_Model (Source));
end Silver_Input_Profile;
