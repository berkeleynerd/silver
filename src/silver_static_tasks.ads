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
   type Worker is record
      Declaration, Completion, Closing : Packages.Name_Span := Packages.No_Name;
      Object_Name, Operation_Name : Packages.Name_Span := Packages.No_Name;
      Target : Packages.Routine_Count_Type := 0;
   end record;
   type Worker_Array is array (Worker_Index) of Worker;
   type Topology is record
      Count : Worker_Count := 0;
      Items : Worker_Array := (others => (others => <>));
   end record;
   Empty : constant Topology := (others => <>);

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
      Declared : Topology) return Topology
     with Global => null,
       Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length,
       Post => (if Completions'Result.Count = 0 then Completions'Result = Empty
                else Completions'Result.Count = Declared.Count and then
                  (for all I in 1 .. Completions'Result.Count =>
                    Completions'Result.Items (I).Target in 1 .. Info.Protected_Routine_Count));
end Silver_Static_Tasks;
