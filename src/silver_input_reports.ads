--  The selected reader is fixed by Silver_Library_Sources. Associate
--  every required flow and proof result with its own site in that source.
--  This is independent of report order and the producer's numeric entity IDs.
package Silver_Input_Reports with SPARK_Mode => On is
   type Duty is
     (Unknown,
      Line_Output, Count_Output, Status_Output, Stop_Output, Bytes_Output,
      Used_Output, Read_Result, Dependencies,
      Postcondition, Line_Lower, Line_Upper, Observed_Byte, Excess_Byte,
      Used_Init, Used_Preserved, LF_Init, LF_Preserved,
      Invalid_Init, Invalid_Preserved, Buffer_Init, Buffer_Preserved,
      LF_Index, Invalid_Index, Read_Precondition, Buffer_Index);
   subtype Flow_Duty is Duty range Line_Output .. Dependencies;
   subtype Proof_Duty is Duty range Postcondition .. Buffer_Index;
   subtype Initialization is Duty range Line_Output .. Read_Result;
   Preservation : constant String := "VC_LOOP_INVARIANT_PRESERV";

   function Site (Line, Column : Natural; Preserve : Boolean) return Duty is
     (case Line is
         when 11 => (if Column = 7 then Read_Result else Unknown),
         when 23 => (case Column is
            when 25 => Line_Output, when 49 => Count_Output, when 52 => Status_Output,
            when others => Unknown),
         when 24 => (if Column = 11 then Dependencies else Unknown),
         when 25 => (case Column is
            when 33 => Stop_Output, when 39 => Bytes_Output, when 46 => Used_Output,
            when others => Unknown),
         when 27 => (if Column /= 43 then Unknown elsif Preserve then Used_Preserved else Used_Init),
         when 28 => (if Column = 13 then Postcondition else Unknown),
         when 29 => (if Column = 46 then LF_Index elsif Column /= 12 then Unknown
                     elsif Preserve then LF_Preserved else LF_Init),
         when 31 => (if Column /= 12 then Unknown elsif Preserve then Invalid_Preserved else Invalid_Init),
         when 32 => (if Column = 36 then Invalid_Index else Unknown),
         when 34 => (case Column is
            when 12 => (if Preserve then Buffer_Preserved else Buffer_Init),
            when 24 => Line_Lower, when 40 => Line_Upper, when others => Unknown),
         when 35 => (if Column = 56 then Observed_Byte else Unknown),
         when 36 => (if Column = 34 then Read_Precondition else Unknown),
         when 48 => (if Column = 47 then Excess_Byte else Unknown),
         when 67 => (if Column = 19 then Buffer_Index else Unknown),
         when others => Unknown);

   function File (Item : Duty) return String is
     (if Item in Line_Output .. Used_Output | Dependencies .. Excess_Byte then "silver_io-input.ads"
      else "silver_io-input.adb");

   function Rule (Item : Duty) return String is
     (case Item is
         when Unknown => "",
         when Initialization => "UNINITIALIZED",
         when Dependencies => "GLOBAL_WRONG",
         when Postcondition => "VC_POSTCONDITION",
         when Line_Lower | Line_Upper => "VC_RANGE_CHECK",
         when Used_Init | LF_Init | Invalid_Init | Buffer_Init => "VC_LOOP_INVARIANT_INIT",
         when Used_Preserved | LF_Preserved | Invalid_Preserved | Buffer_Preserved => Preservation,
         when Read_Precondition => "VC_PRECONDITION",
         when Observed_Byte | Excess_Byte | LF_Index | Invalid_Index | Buffer_Index => "VC_INDEX_CHECK");

   function Message (Item : Duty) return String is
     (case Item is
         when Unknown => "",
         when Line_Output => "initialization of \""Line\"" proved",
         when Count_Output => "initialization of \""N\"" proved",
         when Status_Output => "initialization of \""Status\"" proved",
         when Stop_Output => "initialization of \""Stop\"" proved",
         when Bytes_Output => "initialization of \""Bytes\"" proved",
         when Used_Output => "initialization of \""Used\"" proved",
         when Read_Result => "initialization of \""Got\"" proved",
         when Dependencies => "data dependencies proved",
         when Postcondition => "postcondition proved",
         when Line_Lower | Line_Upper => "range check proved",
         when Used_Init | LF_Init | Invalid_Init | Buffer_Init => "loop invariant initialization proved",
         when Used_Preserved | LF_Preserved | Invalid_Preserved | Buffer_Preserved =>
           "loop invariant preservation proved",
         when Read_Precondition => "precondition proved",
         when Observed_Byte | Excess_Byte | LF_Index | Invalid_Index | Buffer_Index => "index check proved");
end Silver_Input_Reports;
