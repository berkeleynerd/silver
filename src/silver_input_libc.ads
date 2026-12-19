with Ada.Text_IO;
with Interfaces.C;

--  POSIX read on the supported LP64 targets. Convention C passes the
--  in out scalar by address. The caller supplies exactly one byte of storage.
package Silver_Input_Libc with SPARK_Mode => On is
   use type Interfaces.C.size_t;
   function Read_Byte
     (Descriptor : Interfaces.C.int;
      Item       : in out Interfaces.C.unsigned_char;
      Count      : Interfaces.C.size_t) return Interfaces.C.long
     with Import, Convention => C, External_Name => "read",
          Side_Effects, Always_Terminates => False,
          Global => (In_Out => Ada.Text_IO.File_System),
          Pre => Count = 1;
end Silver_Input_Libc;
