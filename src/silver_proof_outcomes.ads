with Ada.Text_IO;
with Silver_Platform;

--  Observations only. No result of this package is evidence sufficient
--  to authorize a build. The original reports remain in the workspace.
package Silver_Proof_Outcomes with SPARK_Mode => On is
   type Summary is record
      Readable, Complete, Malformed, Missing : Boolean := False;
      Foreign_Row, Conflict, Counterexample_Search : Boolean := False;
      Timeout, Step_Limit, Memory_Limit, Unproved, Proved_Goal : Boolean := False;
   end record;

   --  Alternatives compete within one goal. Distinct goals accumulate
   --  independently. A counterexample search is never a proof attempt.
   type Attempts is record
      Valid, Timeout, Step_Limit, Memory_Limit, Other : Boolean := False;
   end record;

   function Combine (Left, Right : Attempts) return Attempts is
     (Valid => Left.Valid or else Right.Valid,
      Timeout => Left.Timeout or else Right.Timeout,
      Step_Limit => Left.Step_Limit or else Right.Step_Limit,
      Memory_Limit => Left.Memory_Limit or else Right.Memory_Limit,
      Other => Left.Other or else Right.Other)
     with Global => null;

   function Include_Goal (Prior : Summary; Goal : Attempts) return Summary is
     (Prior with delta
        Missing => Prior.Missing or else
          (not Goal.Valid and then not Goal.Timeout and then not Goal.Step_Limit
           and then not Goal.Memory_Limit and then not Goal.Other),
        Timeout => Prior.Timeout or else (not Goal.Valid and then Goal.Timeout),
        Step_Limit => Prior.Step_Limit or else (not Goal.Valid and then Goal.Step_Limit),
        Memory_Limit => Prior.Memory_Limit or else (not Goal.Valid and then Goal.Memory_Limit),
        Unproved => Prior.Unproved or else (not Goal.Valid and then Goal.Other),
        Proved_Goal => Prior.Proved_Goal or else Goal.Valid)
     with Global => null;

   procedure Inspect (Name, Body_Name, Spec_Name : String; Result : out Summary)
     with Global => (In_Out => Ada.Text_IO.File_System),
       Pre => Silver_Platform.Valid_Path (Name),
       Post => (if Result.Complete then Result.Readable);
end Silver_Proof_Outcomes;
