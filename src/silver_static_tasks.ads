with Silver_Output_Lexical;
with Silver_Package_Bindings;

--  Read the two suffixes following the protected declaration and completion.
--  The caller supplies the respective original unit prefixes. Positions are
--  absolute offsets in the source pool, including the task's declaration
--  (the producer's owner and check site) and the actual acquisition site.
package Silver_Static_Tasks with SPARK_Mode => On is
   package Packages renames Silver_Package_Bindings;
   use Silver_Output_Lexical;

   subtype Worker_Count is Natural range 0 .. 2;
   subtype Worker_Index is Worker_Count range 1 .. 2;
   --  Zero denotes the ordinary loop. For a periodic worker the five
   --  proof sites are original offsets of the two selector dots, the two
   --  subtractions in the guard and the addition in the update.
   type Periodic_Sites is record
      Period_MS : Natural := 0;
      Milliseconds, Margin_Minus, Seconds, Period_Minus, Addition : Literal_Position := 0;
   end record;
   --  In a computing worker the first receiver/selector pair below is
   --  the entry call. Preserve both definitions and every later name use
   --  separately, in the original program order. All other workers have
   --  an empty Scalar record.
   type Scalar_Sites is record
      Request, Candidate, Take_Actual, Assignment_Target : Packages.Name_Span := Packages.No_Name;
      Function_Name, Function_Actual : Packages.Name_Span := Packages.No_Name;
      Publish_Object, Publish_Name, Publish_Actual : Packages.Name_Span := Packages.No_Name;
   end record;
   type Worker is record
      Declaration, Completion, Closing : Packages.Name_Span := Packages.No_Name;
      Object_Name, Operation_Name : Packages.Name_Span := Packages.No_Name;
      Target : Packages.Routine_Count_Type := 0;
      Timing : Periodic_Sites;
      Scalar : Scalar_Sites;
   end record;
   type Worker_Array is array (Worker_Index) of Worker;
   type Topology is record
      Count : Worker_Count := 0;
      Items : Worker_Array := (others => (others => <>));
   end record;
   Empty : constant Topology := (others => <>);

   --  The only optional context is the complete Ada.Real_Time clause.
   --  At the returned cursor Inspect_Tasks requires package body.
   function Task_Context (Text : String; Start : Cursor) return Cursor
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length
         and then Start <= Text'Last + 1,
       Post => Task_Context'Result in Start .. Text'Last + 1;

   --  Each reader consumes the enclosing package footer and all remaining
   --  trivia. An invalid or partial list never supplies any workers.
   function Declarations
     (Text : String; Start : Literal_Position; Info : Packages.Metadata)
      return Topology
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length,
       Post => (if Declarations'Result.Count = 0 then Declarations'Result = Empty
                else (for all I in 1 .. Declarations'Result.Count =>
                  Packages.Valid_Name (Text, Declarations'Result.Items (I).Declaration)));

   function Completions
     (Text : String; Start : Literal_Position; Info : Packages.Metadata;
      Declared : Topology; Periodic : Boolean := False) return Topology
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length,
       Post => (if Completions'Result.Count = 0 then Completions'Result = Empty
                else Completions'Result.Count = Declared.Count and then
                  (for all I in 1 .. Completions'Result.Count =>
                    Completions'Result.Items (I).Target in 1 .. Info.Protected_Routine_Count));

   --  The scalar route has precisely two tasks after the package function.
   --  Their first targets are 1 (feeder) and 2 (entry), in either order.
   --  The latter also invokes the ordinary function (4) and publisher (3).
   function Scalar_Declarations
     (Text : String; Start : Literal_Position; Info : Packages.Metadata)
      return Topology
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length,
       Post => Scalar_Declarations'Result = Empty or else
         (Scalar_Declarations'Result.Count = 2 and then
           (for all I in Worker_Index =>
              Packages.Valid_Name (Text, Scalar_Declarations'Result.Items (I).Declaration)));

   function Scalar_Completions
     (Text : String; Start : Literal_Position; Info : Packages.Metadata;
      Declared : Topology) return Topology
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length,
       Post => Scalar_Completions'Result = Empty or else
         (Scalar_Completions'Result.Count = 2
          and then Info.Protected_Routine_Count = 3
          and then Scalar_Completions'Result.Items (1).Target /=
            Scalar_Completions'Result.Items (2).Target
          and then (for all I in Worker_Index =>
            Scalar_Completions'Result.Items (I).Target in 1 .. 2));
end Silver_Static_Tasks;
