with Ada.Text_IO;
with Silver_Package_Bindings;
with Silver_Static_Tasks;

package Silver_Static_Task_Evidence with SPARK_Mode => On is
   --  Info and Workers are the inventory of the original application.
   --  Compare the two ALI phases of each unit and check the complete
   --  worker, protected operation and singleton graph against that inventory.
   procedure Assess
     (Report_Directory, Package_Stem, Source : String;
      Info : Silver_Package_Bindings.Metadata; Workers : Silver_Static_Tasks.Topology;
      Complete : out Boolean)
     with Global => (In_Out => Ada.Text_IO.File_System);
end Silver_Static_Task_Evidence;
