with Ada.Text_IO;
with Interfaces.C;
with Silver_Application_Report_Metadata;
with Silver_Application_Units;
with Silver_Libraries;
with Silver_Platform;

--  Best-effort notices. A failed write must not select the exit status.
package Silver_Diagnostics with SPARK_Mode => On is
   procedure Line (Text : String)
     with Global => (In_Out => Ada.Text_IO.File_System);

   --  Failure-only observations. No result can authorize a build, and the
   --  caller has already set the exit status. Keep all workspace files intact.
   procedure Describe
     (Directory : Silver_Platform.Workspace_Path; Status, Error_Number : Interfaces.C.int;
      Proof_Command, Main_Source, Project_Text, Package_Stem, Configuration_Text : String;
      Sources : Silver_Application_Units.Bundle;
      Library_Sources : Silver_Libraries.Source_Set;
      Output_Mode, Input_Mode, Package_Mode, Protected_Mode : Boolean)
     with Global => (In_Out => (Ada.Text_IO.File_System, Silver_Platform.Read_Bytes,
                                Silver_Platform.Read_Count, Silver_Platform.Read_Ended,
                                Silver_Platform.Read_Closed)),
          Pre => Package_Stem'Length <= Silver_Application_Report_Metadata.Max_Package_Stem_Length
            and then (if Package_Mode then Silver_Application_Units.Valid (Sources));
end Silver_Diagnostics;
