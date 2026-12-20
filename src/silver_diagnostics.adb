with Silver_Build;
with Silver_Library_Reports;
with Silver_Numbers;
with Silver_Output_Libc;
with Silver_Proof_Outcomes;
with System;

package body Silver_Diagnostics with SPARK_Mode => On is
   use type Interfaces.C.int;
   use Silver_Platform;
   package Units renames Silver_Application_Units;
   package Libraries renames Silver_Libraries;
   package Reports renames Silver_Library_Reports;

   --  Keep installation paths and the command on one line. Encode the
   --  escape byte itself so the original bytes can always be recovered.
   function Encoded (Item : Character) return String
     with Global => null
   is
      Hex : constant String := "0123456789ABCDEF";
   begin
      if Item in ' ' .. '~' and then Item /= '\' then
         return String'(1 => Item);
      end if;
      return "\x" & Hex (1 + Character'Pos (Item) / 16)
        & Hex (1 + Character'Pos (Item) rem 16);
   end Encoded;

   --  The ordinary application output wrapper sets status 1 on a failed
   --  write. These diagnostics must preserve the original failure status.
   procedure Put (Text : String) is
      Status : Interfaces.C.int;
   begin
      for Item of Text loop
         for Byte of Encoded (Item) loop
            Status := Silver_Output_Libc.Put_Byte (Character'Pos (Byte));
            if Status /= Character'Pos (Byte) then return; end if;
         end loop;
      end loop;
   end Put;

   procedure Line (Text : String) is
      Status, Flush_Status : Interfaces.C.int;
      pragma Unreferenced (Flush_Status);
   begin
      Put (Text);
      Status := Silver_Output_Libc.Put_Byte (10);
      if Status = 10 then
         Flush_Status := Silver_Output_Libc.Flush (System.Null_Address);
      end if;
   end Line;

   procedure Show_Number (Status : Interfaces.C.int) is
      use Silver_Numbers;
   begin
      if Status >= 0 then
         Line (Decimal (Natural (Status)));
      else
         --  Even the most negative C int can be displayed without
         --  negating it. A negative return is not a child signal number.
         Put ("-");
         if Status <= -10 then
            Put (Decimal (Natural (-(Status / 10))));
         end if;
         Line (Decimal (Natural (-(Status rem 10))));
      end if;
   end Show_Number;

   procedure Snapshot (Directory : Workspace_Path; Name, Expected : String)
     with Pre => Name'Length <= Max_Path_Length
   is
      Path : constant String := Directory & "/" & Name;
   begin
      if not Valid_Path (Path) or else Expected'Length > Max_File_Length then
         Line ("Snapshot unreadable: " & Name);
         return;
      end if;
      declare
         Observed : String (1 .. Natural'Max (1, Expected'Length));
         Last : Natural;
         Too_Long, Success : Boolean;
      begin
         Read_File (Path, Observed, Last, Too_Long, Success);
         if not Success then
            --  Read_File retains the bytes already read. A later I/O
            --  failure cannot undo an observed mismatch or excess byte.
            if Too_Long or else Last > Expected'Length or else
              (Last > 0 and then Observed (1 .. Last) /=
                Expected (Expected'First .. Expected'First + (Last - 1)))
            then
               Line ("Snapshot changed: " & Name);
            end if;
            Line ("Snapshot unreadable: " & Name);
         elsif Too_Long or else Observed (1 .. Last) /= Expected then
            Line ("Snapshot changed: " & Name);
         else
            pragma Assert (Static => Read_Ended and then Read_Closed
              and then Read_Bytes (1 .. Read_Count) = Expected);
            Line ("Snapshot matched: " & Name);
         end if;
      end;
   end Snapshot;

   procedure Report
     (Directory : Workspace_Path; Stem : String;
      Indexed : Boolean := False; Has_Body : Boolean := True; Has_Spec : Boolean := True)
     with Pre => Stem'Length <= Silver_Application_Report_Metadata.Max_Package_Stem_Length
   is
      --  Concatenation inherits the nonempty left operand's lower bound.
      --  Leave room for the suffix even for a slice at Positive'Last.
      Base : constant String (1 .. Stem'Length) := Stem;
      Name : constant String := Base & (if Indexed then "~1.spark" else ".spark");
      Path : constant String := Directory & "/obj/gnatprove/" & Name;
      Seen : Silver_Proof_Outcomes.Summary;
   begin
      if Valid_Path (Path) then
         Silver_Proof_Outcomes.Inspect
           (Path, (if Has_Body then Base & ".adb" else ""),
            (if Has_Spec then Base & ".ads" else ""), Seen);
      end if;
      --  Read refers to the JSON stream alone. These flags can coexist,
      --  e.g. distinct goals can be proved and unproved in one report.
      Line ("Report " & Name & ": "
        & (if not Seen.Readable then "unavailable"
           elsif Seen.Complete then "read" else "incomplete")
        & (if Seen.Malformed then " malformed" else "")
        & (if Seen.Missing then " missing" else "")
        & (if Seen.Foreign_Row then " foreign-source" else "")
        & (if Seen.Conflict then " conflicting" else "")
        & (if Seen.Timeout then " timeout" else "")
        & (if Seen.Step_Limit then " step-limit" else "")
        & (if Seen.Memory_Limit then " memory-limit" else "")
        & (if Seen.Unproved then " unproved" else "")
        & (if Seen.Proved_Goal then " proved-goal" else "")
        & (if Seen.Counterexample_Search then " ce-search" else ""));
   end Report;

   procedure Describe
     (Directory : Silver_Platform.Workspace_Path; Status, Error_Number : Interfaces.C.int;
      Proof_Command, Main_Source, Project_Text, Package_Stem, Configuration_Text : String;
      Sources : Silver_Application_Units.Bundle;
      Library_Sources : Silver_Libraries.Source_Set;
      Output_Mode, Input_Mode, Package_Mode, Protected_Mode : Boolean)
   is
      Base : constant String (1 .. Package_Stem'Length) := Package_Stem;
   begin
      Line ("Verification did not succeed for admitted Silver. No build attempted.");
      Put ("Raw system status: ");
      Show_Number (Status);
      if Status = -1 then
         Put ("System errno: ");
         Show_Number (Error_Number);
         --  ENOMEM is 12 on both hosts. EAGAIN has different values.
         --  Neither identifies physical RAM or a descendant's failure.
         if Error_Number = 12 then
            Line ("System resource error: ENOMEM");
         elsif (Error_Number = 11 and then Silver_Build.Host in "linux-x86_64" | "linux-aarch64")
           or else (Error_Number = 35 and then Silver_Build.Host in "macos-x86_64" | "macos-aarch64")
         then
            Line ("System resource error: EAGAIN");
         else
            Line ("System cause undetermined.");
         end if;
      else
         Line ("Proof command cause undetermined.");
      end if;
      Line ("Verification workspace: " & Directory);
      Put ("Verification command: ");
      Line (Proof_Command);

      Snapshot (Directory, "main.adb", Main_Source);
      Snapshot (Directory, "program.gpr", Project_Text);
      if Package_Mode then
         Snapshot (Directory, Base & ".ads",
                   Units.Unit_Source (Sources, Units.Package_Specification));
         Snapshot (Directory, Base & ".adb",
                   Units.Unit_Source (Sources, Units.Package_Body));
         if Protected_Mode then
            Snapshot (Directory, "ravenscar.adc", Configuration_Text);
         end if;
      end if;
      if Output_Mode then
         for Kind in Libraries.Unit_Kind'First .. Libraries.Last_Unit (Input_Mode) loop
            Snapshot (Directory, Libraries.File_Name (Kind),
                      Library_Sources.Bytes (Kind) (1 .. Library_Sources.Lengths (Kind)));
         end loop;
      end if;

      Report (Directory, "main", Indexed => True, Has_Spec => False);
      if Package_Mode then
         Report (Directory, Package_Stem, Indexed => True);
      end if;
      if Output_Mode then
         --  Mirror Silver_Libraries.Check_Proof_Evidence's selection.
         --  Continue even when one report is absent or unreadable.
         for Kind in Reports.Report_Kind'First .. Libraries.Last_Report (Input_Mode) loop
            Report (Directory,
              (case Kind is
                 when Reports.Library_Body => "silver_io",
                 when Reports.Imported_Interface => "silver_output_libc",
                 when Reports.Arguments_Body => "silver_arguments",
                 when Reports.Runtime_Interface => "silver_runtime",
                 when Reports.Input_Body => "silver_io-input",
                 when Reports.Input_Interface => "silver_input_libc"),
              Has_Body => Kind in Reports.Library_Body | Reports.Arguments_Body | Reports.Input_Body);
         end loop;
      end if;
   end Describe;
end Silver_Diagnostics;
