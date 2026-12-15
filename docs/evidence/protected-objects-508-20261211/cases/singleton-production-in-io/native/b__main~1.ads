pragma Warnings (Off);
pragma Ada_95;
with System;
with System.Parameters;
with System.Secondary_Stack;
package ada_main is

   gnat_argc : Integer;
   gnat_argv : System.Address;
   gnat_envp : System.Address;

   pragma Import (C, gnat_argc);
   pragma Import (C, gnat_argv);
   pragma Import (C, gnat_envp);

   gnat_exit_status : Integer;
   pragma Import (C, gnat_exit_status);

   GNAT_Version : constant String :=
                    "GNAT Version: 16.1.0" & ASCII.NUL;
   pragma Export (C, GNAT_Version, "__gnat_version");

   GNAT_Version_Address : constant System.Address := GNAT_Version'Address;
   pragma Export (C, GNAT_Version_Address, "__gnat_version_address");

   Ada_Main_Program_Name : constant String := "_ada_main" & ASCII.NUL;
   pragma Export (C, Ada_Main_Program_Name, "__gnat_ada_main_program_name");

   procedure adainit;
   pragma Export (C, adainit, "adainit");

   procedure adafinal;
   pragma Export (C, adafinal, "adafinal");

   function main
     (argc : Integer;
      argv : System.Address;
      envp : System.Address)
      return Integer;
   pragma Export (C, main, "main");

   type Version_32 is mod 2 ** 32;
   u00001 : constant Version_32 := 16#dec45769#;
   pragma Export (C, u00001, "mainB");
   u00002 : constant Version_32 := 16#b2cfab41#;
   pragma Export (C, u00002, "system__standard_libraryB");
   u00003 : constant Version_32 := 16#f0b96e04#;
   pragma Export (C, u00003, "system__standard_libraryS");
   u00004 : constant Version_32 := 16#a201b8c5#;
   pragma Export (C, u00004, "ada__strings__text_buffersB");
   u00005 : constant Version_32 := 16#a7cfd09b#;
   pragma Export (C, u00005, "ada__strings__text_buffersS");
   u00006 : constant Version_32 := 16#76789da1#;
   pragma Export (C, u00006, "adaS");
   u00007 : constant Version_32 := 16#e6d4fa36#;
   pragma Export (C, u00007, "ada__stringsS");
   u00008 : constant Version_32 := 16#e2b7c99d#;
   pragma Export (C, u00008, "systemS");
   u00009 : constant Version_32 := 16#45e1965e#;
   pragma Export (C, u00009, "system__exception_tableB");
   u00010 : constant Version_32 := 16#6f9cbf84#;
   pragma Export (C, u00010, "system__exception_tableS");
   u00011 : constant Version_32 := 16#7fa0a598#;
   pragma Export (C, u00011, "system__soft_linksB");
   u00012 : constant Version_32 := 16#c40bf0df#;
   pragma Export (C, u00012, "system__soft_linksS");
   u00013 : constant Version_32 := 16#33935a56#;
   pragma Export (C, u00013, "system__secondary_stackB");
   u00014 : constant Version_32 := 16#d845cfdc#;
   pragma Export (C, u00014, "system__secondary_stackS");
   u00015 : constant Version_32 := 16#04356d51#;
   pragma Export (C, u00015, "ada__exceptionsB");
   u00016 : constant Version_32 := 16#677117e5#;
   pragma Export (C, u00016, "ada__exceptionsS");
   u00017 : constant Version_32 := 16#85bf25f7#;
   pragma Export (C, u00017, "ada__exceptions__last_chance_handlerB");
   u00018 : constant Version_32 := 16#c1262c0b#;
   pragma Export (C, u00018, "ada__exceptions__last_chance_handlerS");
   u00019 : constant Version_32 := 16#d01276af#;
   pragma Export (C, u00019, "system__exceptionsS");
   u00020 : constant Version_32 := 16#c367aa24#;
   pragma Export (C, u00020, "system__exceptions__machineB");
   u00021 : constant Version_32 := 16#8d1d496c#;
   pragma Export (C, u00021, "system__exceptions__machineS");
   u00022 : constant Version_32 := 16#2f7ce883#;
   pragma Export (C, u00022, "system__exceptions_debugB");
   u00023 : constant Version_32 := 16#d2b991ce#;
   pragma Export (C, u00023, "system__exceptions_debugS");
   u00024 : constant Version_32 := 16#7597daaf#;
   pragma Export (C, u00024, "system__img_intS");
   u00025 : constant Version_32 := 16#2e691d75#;
   pragma Export (C, u00025, "system__storage_elementsS");
   u00026 : constant Version_32 := 16#5c7d9c20#;
   pragma Export (C, u00026, "system__tracebackB");
   u00027 : constant Version_32 := 16#642d3d20#;
   pragma Export (C, u00027, "system__tracebackS");
   u00028 : constant Version_32 := 16#5f6b6486#;
   pragma Export (C, u00028, "system__traceback_entriesB");
   u00029 : constant Version_32 := 16#2aab7611#;
   pragma Export (C, u00029, "system__traceback_entriesS");
   u00030 : constant Version_32 := 16#61e81064#;
   pragma Export (C, u00030, "system__traceback__symbolicB");
   u00031 : constant Version_32 := 16#3e2e1203#;
   pragma Export (C, u00031, "system__traceback__symbolicS");
   u00032 : constant Version_32 := 16#179d7d28#;
   pragma Export (C, u00032, "ada__containersS");
   u00033 : constant Version_32 := 16#701f9d88#;
   pragma Export (C, u00033, "ada__exceptions__tracebackB");
   u00034 : constant Version_32 := 16#47e3d2a3#;
   pragma Export (C, u00034, "ada__exceptions__tracebackS");
   u00035 : constant Version_32 := 16#9111f9c1#;
   pragma Export (C, u00035, "interfacesS");
   u00036 : constant Version_32 := 16#b9ada65a#;
   pragma Export (C, u00036, "interfaces__cB");
   u00037 : constant Version_32 := 16#09d5a0e7#;
   pragma Export (C, u00037, "interfaces__cS");
   u00038 : constant Version_32 := 16#3007a9ef#;
   pragma Export (C, u00038, "system__parametersB");
   u00039 : constant Version_32 := 16#431962c1#;
   pragma Export (C, u00039, "system__parametersS");
   u00040 : constant Version_32 := 16#0978786d#;
   pragma Export (C, u00040, "system__bounded_stringsB");
   u00041 : constant Version_32 := 16#954ae884#;
   pragma Export (C, u00041, "system__bounded_stringsS");
   u00042 : constant Version_32 := 16#22b1fb99#;
   pragma Export (C, u00042, "system__crtlB");
   u00043 : constant Version_32 := 16#c12207f7#;
   pragma Export (C, u00043, "system__crtlS");
   u00044 : constant Version_32 := 16#71c7401b#;
   pragma Export (C, u00044, "system__dwarf_linesB");
   u00045 : constant Version_32 := 16#029d32b0#;
   pragma Export (C, u00045, "system__dwarf_linesS");
   u00046 : constant Version_32 := 16#5b4659fa#;
   pragma Export (C, u00046, "ada__charactersS");
   u00047 : constant Version_32 := 16#75913d83#;
   pragma Export (C, u00047, "ada__characters__handlingB");
   u00048 : constant Version_32 := 16#729cc5db#;
   pragma Export (C, u00048, "ada__characters__handlingS");
   u00049 : constant Version_32 := 16#cde9ea2d#;
   pragma Export (C, u00049, "ada__characters__latin_1S");
   u00050 : constant Version_32 := 16#9a8aed35#;
   pragma Export (C, u00050, "ada__strings__mapsB");
   u00051 : constant Version_32 := 16#879d83f1#;
   pragma Export (C, u00051, "ada__strings__mapsS");
   u00052 : constant Version_32 := 16#d55f7fbe#;
   pragma Export (C, u00052, "system__bit_opsB");
   u00053 : constant Version_32 := 16#2f4465a1#;
   pragma Export (C, u00053, "system__bit_opsS");
   u00054 : constant Version_32 := 16#189db6c4#;
   pragma Export (C, u00054, "system__unsigned_typesS");
   u00055 : constant Version_32 := 16#5c2ece6d#;
   pragma Export (C, u00055, "ada__strings__maps__constantsS");
   u00056 : constant Version_32 := 16#f9910acc#;
   pragma Export (C, u00056, "system__address_imageB");
   u00057 : constant Version_32 := 16#435b54a7#;
   pragma Export (C, u00057, "system__address_imageS");
   u00058 : constant Version_32 := 16#d7092338#;
   pragma Export (C, u00058, "system__img_address_32S");
   u00059 : constant Version_32 := 16#fa2982ba#;
   pragma Export (C, u00059, "system__img_address_64S");
   u00060 : constant Version_32 := 16#b9ea0573#;
   pragma Export (C, u00060, "system__img_unsS");
   u00061 : constant Version_32 := 16#20ec7aa3#;
   pragma Export (C, u00061, "system__ioB");
   u00062 : constant Version_32 := 16#7cf53ed2#;
   pragma Export (C, u00062, "system__ioS");
   u00063 : constant Version_32 := 16#e15ca368#;
   pragma Export (C, u00063, "system__mmapB");
   u00064 : constant Version_32 := 16#5d1b9a97#;
   pragma Export (C, u00064, "system__mmapS");
   u00065 : constant Version_32 := 16#367911c4#;
   pragma Export (C, u00065, "ada__io_exceptionsS");
   u00066 : constant Version_32 := 16#193b6ddb#;
   pragma Export (C, u00066, "system__mmap__os_interfaceB");
   u00067 : constant Version_32 := 16#f34495e5#;
   pragma Export (C, u00067, "system__mmap__os_interfaceS");
   u00068 : constant Version_32 := 16#7d07d9b0#;
   pragma Export (C, u00068, "system__mmap__unixS");
   u00069 : constant Version_32 := 16#861c956a#;
   pragma Export (C, u00069, "system__os_libB");
   u00070 : constant Version_32 := 16#dc62b743#;
   pragma Export (C, u00070, "system__os_libS");
   u00071 : constant Version_32 := 16#94d23d25#;
   pragma Export (C, u00071, "system__atomic_operations__test_and_setB");
   u00072 : constant Version_32 := 16#57acee8e#;
   pragma Export (C, u00072, "system__atomic_operations__test_and_setS");
   u00073 : constant Version_32 := 16#25d4b3b8#;
   pragma Export (C, u00073, "system__atomic_operationsS");
   u00074 : constant Version_32 := 16#553a519e#;
   pragma Export (C, u00074, "system__atomic_primitivesB");
   u00075 : constant Version_32 := 16#d8f6eff3#;
   pragma Export (C, u00075, "system__atomic_primitivesS");
   u00076 : constant Version_32 := 16#14fb286b#;
   pragma Export (C, u00076, "system__case_utilB");
   u00077 : constant Version_32 := 16#3c4f28f7#;
   pragma Export (C, u00077, "system__case_utilS");
   u00078 : constant Version_32 := 16#8b956324#;
   pragma Export (C, u00078, "system__case_util_nssB");
   u00079 : constant Version_32 := 16#87d84db7#;
   pragma Export (C, u00079, "system__case_util_nssS");
   u00080 : constant Version_32 := 16#256dbbe5#;
   pragma Export (C, u00080, "system__stringsB");
   u00081 : constant Version_32 := 16#7935c985#;
   pragma Export (C, u00081, "system__stringsS");
   u00082 : constant Version_32 := 16#8d759e14#;
   pragma Export (C, u00082, "system__object_readerB");
   u00083 : constant Version_32 := 16#ee235c84#;
   pragma Export (C, u00083, "system__object_readerS");
   u00084 : constant Version_32 := 16#b14bacb0#;
   pragma Export (C, u00084, "system__val_lliS");
   u00085 : constant Version_32 := 16#7d4c7c5b#;
   pragma Export (C, u00085, "system__val_lluS");
   u00086 : constant Version_32 := 16#0d1904b9#;
   pragma Export (C, u00086, "system__val_utilB");
   u00087 : constant Version_32 := 16#0e1c2bbe#;
   pragma Export (C, u00087, "system__val_utilS");
   u00088 : constant Version_32 := 16#382ef1e7#;
   pragma Export (C, u00088, "system__exception_tracesB");
   u00089 : constant Version_32 := 16#0e2fa0fb#;
   pragma Export (C, u00089, "system__exception_tracesS");
   u00090 : constant Version_32 := 16#fd158a37#;
   pragma Export (C, u00090, "system__wch_conB");
   u00091 : constant Version_32 := 16#3bb4eafe#;
   pragma Export (C, u00091, "system__wch_conS");
   u00092 : constant Version_32 := 16#5c289972#;
   pragma Export (C, u00092, "system__wch_stwB");
   u00093 : constant Version_32 := 16#16a5c6ff#;
   pragma Export (C, u00093, "system__wch_stwS");
   u00094 : constant Version_32 := 16#7cd63de5#;
   pragma Export (C, u00094, "system__wch_cnvB");
   u00095 : constant Version_32 := 16#3d74208e#;
   pragma Export (C, u00095, "system__wch_cnvS");
   u00096 : constant Version_32 := 16#e538de43#;
   pragma Export (C, u00096, "system__wch_jisB");
   u00097 : constant Version_32 := 16#88c342a4#;
   pragma Export (C, u00097, "system__wch_jisS");
   u00098 : constant Version_32 := 16#0286ce9f#;
   pragma Export (C, u00098, "system__soft_links__initializeB");
   u00099 : constant Version_32 := 16#ac2e8b53#;
   pragma Export (C, u00099, "system__soft_links__initializeS");
   u00100 : constant Version_32 := 16#8599b27b#;
   pragma Export (C, u00100, "system__stack_checkingB");
   u00101 : constant Version_32 := 16#25e8dc8b#;
   pragma Export (C, u00101, "system__stack_checkingS");
   u00102 : constant Version_32 := 16#8b7604c4#;
   pragma Export (C, u00102, "ada__strings__utf_encodingB");
   u00103 : constant Version_32 := 16#c9e86997#;
   pragma Export (C, u00103, "ada__strings__utf_encodingS");
   u00104 : constant Version_32 := 16#bb780f45#;
   pragma Export (C, u00104, "ada__strings__utf_encoding__stringsB");
   u00105 : constant Version_32 := 16#b85ff4b6#;
   pragma Export (C, u00105, "ada__strings__utf_encoding__stringsS");
   u00106 : constant Version_32 := 16#d1d1ed0b#;
   pragma Export (C, u00106, "ada__strings__utf_encoding__wide_stringsB");
   u00107 : constant Version_32 := 16#5678478f#;
   pragma Export (C, u00107, "ada__strings__utf_encoding__wide_stringsS");
   u00108 : constant Version_32 := 16#c2b98963#;
   pragma Export (C, u00108, "ada__strings__utf_encoding__wide_wide_stringsB");
   u00109 : constant Version_32 := 16#d7af3358#;
   pragma Export (C, u00109, "ada__strings__utf_encoding__wide_wide_stringsS");
   u00110 : constant Version_32 := 16#df45aed8#;
   pragma Export (C, u00110, "ada__tagsB");
   u00111 : constant Version_32 := 16#99822aba#;
   pragma Export (C, u00111, "ada__tagsS");
   u00112 : constant Version_32 := 16#3548d972#;
   pragma Export (C, u00112, "system__htableB");
   u00113 : constant Version_32 := 16#636e9176#;
   pragma Export (C, u00113, "system__htableS");
   u00114 : constant Version_32 := 16#1f1abe38#;
   pragma Export (C, u00114, "system__string_hashB");
   u00115 : constant Version_32 := 16#c42b1109#;
   pragma Export (C, u00115, "system__string_hashS");
   u00116 : constant Version_32 := 16#e1f8b3cd#;
   pragma Export (C, u00116, "protected_exampleB");
   u00117 : constant Version_32 := 16#54737ea8#;
   pragma Export (C, u00117, "protected_exampleS");
   u00118 : constant Version_32 := 16#26693882#;
   pragma Export (C, u00118, "system__tasking__protected_objectsB");
   u00119 : constant Version_32 := 16#4f637f16#;
   pragma Export (C, u00119, "system__tasking__protected_objectsS");
   u00120 : constant Version_32 := 16#202da2c8#;
   pragma Export (C, u00120, "system__soft_links__taskingB");
   u00121 : constant Version_32 := 16#13803e06#;
   pragma Export (C, u00121, "system__soft_links__taskingS");
   u00122 : constant Version_32 := 16#3880736e#;
   pragma Export (C, u00122, "ada__exceptions__is_null_occurrenceB");
   u00123 : constant Version_32 := 16#4e579345#;
   pragma Export (C, u00123, "ada__exceptions__is_null_occurrenceS");
   u00124 : constant Version_32 := 16#015c5af4#;
   pragma Export (C, u00124, "system__task_primitivesS");
   u00125 : constant Version_32 := 16#9c1978b7#;
   pragma Export (C, u00125, "system__os_interfaceB");
   u00126 : constant Version_32 := 16#388dddc5#;
   pragma Export (C, u00126, "system__os_interfaceS");
   u00127 : constant Version_32 := 16#75266e31#;
   pragma Export (C, u00127, "system__c_timeB");
   u00128 : constant Version_32 := 16#0c19ab29#;
   pragma Export (C, u00128, "system__c_timeS");
   u00129 : constant Version_32 := 16#e91b7be9#;
   pragma Export (C, u00129, "system__os_constantsS");
   u00130 : constant Version_32 := 16#af5bdfd1#;
   pragma Export (C, u00130, "system__linuxS");
   u00131 : constant Version_32 := 16#fae11091#;
   pragma Export (C, u00131, "system__os_locksS");
   u00132 : constant Version_32 := 16#633ea1bd#;
   pragma Export (C, u00132, "system__task_primitives__operationsB");
   u00133 : constant Version_32 := 16#d85d0a42#;
   pragma Export (C, u00133, "system__task_primitives__operationsS");
   u00134 : constant Version_32 := 16#c1cacce1#;
   pragma Export (C, u00134, "system__interrupt_managementB");
   u00135 : constant Version_32 := 16#2cb0539e#;
   pragma Export (C, u00135, "system__interrupt_managementS");
   u00136 : constant Version_32 := 16#414d8432#;
   pragma Export (C, u00136, "system__multiprocessorsB");
   u00137 : constant Version_32 := 16#da1b56ee#;
   pragma Export (C, u00137, "system__multiprocessorsS");
   u00138 : constant Version_32 := 16#d61fa080#;
   pragma Export (C, u00138, "system__os_primitivesB");
   u00139 : constant Version_32 := 16#e54aac6b#;
   pragma Export (C, u00139, "system__os_primitivesS");
   u00140 : constant Version_32 := 16#4ee862d1#;
   pragma Export (C, u00140, "system__task_infoB");
   u00141 : constant Version_32 := 16#0ffe00b9#;
   pragma Export (C, u00141, "system__task_infoS");
   u00142 : constant Version_32 := 16#579d64c6#;
   pragma Export (C, u00142, "system__taskingB");
   u00143 : constant Version_32 := 16#a4a2198b#;
   pragma Export (C, u00143, "system__taskingS");
   u00144 : constant Version_32 := 16#7c6f2528#;
   pragma Export (C, u00144, "system__stack_usageB");
   u00145 : constant Version_32 := 16#1360a923#;
   pragma Export (C, u00145, "system__stack_usageS");
   u00146 : constant Version_32 := 16#3779e0d0#;
   pragma Export (C, u00146, "system__tasking__debugB");
   u00147 : constant Version_32 := 16#fdf464bc#;
   pragma Export (C, u00147, "system__tasking__debugS");
   u00148 : constant Version_32 := 16#ca878138#;
   pragma Export (C, u00148, "system__concat_2B");
   u00149 : constant Version_32 := 16#574cba6a#;
   pragma Export (C, u00149, "system__concat_2S");
   u00150 : constant Version_32 := 16#752a67ed#;
   pragma Export (C, u00150, "system__concat_3B");
   u00151 : constant Version_32 := 16#68cdd03f#;
   pragma Export (C, u00151, "system__concat_3S");
   u00152 : constant Version_32 := 16#dac257db#;
   pragma Export (C, u00152, "system__img_lliS");
   u00153 : constant Version_32 := 16#669dc7af#;
   pragma Export (C, u00153, "silver_ioB");
   u00154 : constant Version_32 := 16#ee044e78#;
   pragma Export (C, u00154, "silver_ioS");
   u00155 : constant Version_32 := 16#0bbc5284#;
   pragma Export (C, u00155, "silver_output_libcS");
   u00156 : constant Version_32 := 16#c7620b41#;
   pragma Export (C, u00156, "ada__text_ioB");
   u00157 : constant Version_32 := 16#2e7275c8#;
   pragma Export (C, u00157, "ada__text_ioS");
   u00158 : constant Version_32 := 16#6e6e3f5b#;
   pragma Export (C, u00158, "ada__streamsB");
   u00159 : constant Version_32 := 16#bd793559#;
   pragma Export (C, u00159, "ada__streamsS");
   u00160 : constant Version_32 := 16#44f765f3#;
   pragma Export (C, u00160, "system__put_imagesB");
   u00161 : constant Version_32 := 16#f2a8455f#;
   pragma Export (C, u00161, "system__put_imagesS");
   u00162 : constant Version_32 := 16#22b9eb9f#;
   pragma Export (C, u00162, "ada__strings__text_buffers__utilsB");
   u00163 : constant Version_32 := 16#89062ac3#;
   pragma Export (C, u00163, "ada__strings__text_buffers__utilsS");
   u00164 : constant Version_32 := 16#1cacf006#;
   pragma Export (C, u00164, "interfaces__c_streamsB");
   u00165 : constant Version_32 := 16#ecfa876a#;
   pragma Export (C, u00165, "interfaces__c_streamsS");
   u00166 : constant Version_32 := 16#a94e7662#;
   pragma Export (C, u00166, "system__file_ioB");
   u00167 : constant Version_32 := 16#84f89cdb#;
   pragma Export (C, u00167, "system__file_ioS");
   u00168 : constant Version_32 := 16#7598b591#;
   pragma Export (C, u00168, "ada__finalizationS");
   u00169 : constant Version_32 := 16#d00f339c#;
   pragma Export (C, u00169, "system__finalization_rootB");
   u00170 : constant Version_32 := 16#e8cbf749#;
   pragma Export (C, u00170, "system__finalization_rootS");
   u00171 : constant Version_32 := 16#8e328749#;
   pragma Export (C, u00171, "system__finalization_primitivesB");
   u00172 : constant Version_32 := 16#64e3a357#;
   pragma Export (C, u00172, "system__finalization_primitivesS");
   u00173 : constant Version_32 := 16#880c7e1a#;
   pragma Export (C, u00173, "system__file_control_blockS");
   u00174 : constant Version_32 := 16#a56a70fa#;
   pragma Export (C, u00174, "system__memoryB");
   u00175 : constant Version_32 := 16#fa235587#;
   pragma Export (C, u00175, "system__memoryS");

   --  BEGIN ELABORATION ORDER
   --  ada%s
   --  ada.characters%s
   --  ada.characters.latin_1%s
   --  interfaces%s
   --  system%s
   --  system.atomic_operations%s
   --  system.case_util_nss%s
   --  system.case_util_nss%b
   --  system.io%s
   --  system.io%b
   --  system.parameters%s
   --  system.parameters%b
   --  system.crtl%s
   --  system.crtl%b
   --  interfaces.c_streams%s
   --  interfaces.c_streams%b
   --  system.storage_elements%s
   --  system.img_address_32%s
   --  system.img_address_64%s
   --  system.stack_checking%s
   --  system.stack_checking%b
   --  system.string_hash%s
   --  system.string_hash%b
   --  system.htable%s
   --  system.htable%b
   --  system.strings%s
   --  system.strings%b
   --  system.traceback_entries%s
   --  system.traceback_entries%b
   --  system.unsigned_types%s
   --  system.wch_con%s
   --  system.wch_con%b
   --  system.wch_jis%s
   --  system.wch_jis%b
   --  system.wch_cnv%s
   --  system.wch_cnv%b
   --  system.concat_2%s
   --  system.concat_2%b
   --  system.concat_3%s
   --  system.concat_3%b
   --  system.img_int%s
   --  system.stack_usage%s
   --  system.stack_usage%b
   --  system.img_lli%s
   --  system.img_uns%s
   --  system.traceback%s
   --  system.traceback%b
   --  ada.characters.handling%s
   --  system.atomic_operations.test_and_set%s
   --  system.case_util%s
   --  system.os_lib%s
   --  system.secondary_stack%s
   --  system.standard_library%s
   --  ada.exceptions%s
   --  system.exceptions_debug%s
   --  system.exceptions_debug%b
   --  system.soft_links%s
   --  system.val_util%s
   --  system.val_util%b
   --  system.val_llu%s
   --  system.val_lli%s
   --  system.wch_stw%s
   --  system.wch_stw%b
   --  ada.exceptions.last_chance_handler%s
   --  ada.exceptions.last_chance_handler%b
   --  ada.exceptions.traceback%s
   --  ada.exceptions.traceback%b
   --  system.address_image%s
   --  system.address_image%b
   --  system.bit_ops%s
   --  system.bit_ops%b
   --  system.bounded_strings%s
   --  system.bounded_strings%b
   --  system.case_util%b
   --  system.exception_table%s
   --  system.exception_table%b
   --  ada.containers%s
   --  ada.io_exceptions%s
   --  ada.strings%s
   --  ada.strings.maps%s
   --  ada.strings.maps%b
   --  ada.strings.maps.constants%s
   --  interfaces.c%s
   --  interfaces.c%b
   --  system.atomic_primitives%s
   --  system.atomic_primitives%b
   --  system.exceptions%s
   --  system.exceptions.machine%s
   --  system.exceptions.machine%b
   --  ada.characters.handling%b
   --  system.atomic_operations.test_and_set%b
   --  system.exception_traces%s
   --  system.exception_traces%b
   --  system.memory%s
   --  system.memory%b
   --  system.mmap%s
   --  system.mmap.os_interface%s
   --  system.mmap%b
   --  system.mmap.unix%s
   --  system.mmap.os_interface%b
   --  system.object_reader%s
   --  system.object_reader%b
   --  system.dwarf_lines%s
   --  system.dwarf_lines%b
   --  system.os_lib%b
   --  system.secondary_stack%b
   --  system.soft_links.initialize%s
   --  system.soft_links.initialize%b
   --  system.soft_links%b
   --  system.standard_library%b
   --  system.traceback.symbolic%s
   --  system.traceback.symbolic%b
   --  ada.exceptions%b
   --  ada.exceptions.is_null_occurrence%s
   --  ada.exceptions.is_null_occurrence%b
   --  ada.strings.utf_encoding%s
   --  ada.strings.utf_encoding%b
   --  ada.strings.utf_encoding.strings%s
   --  ada.strings.utf_encoding.strings%b
   --  ada.strings.utf_encoding.wide_strings%s
   --  ada.strings.utf_encoding.wide_strings%b
   --  ada.strings.utf_encoding.wide_wide_strings%s
   --  ada.strings.utf_encoding.wide_wide_strings%b
   --  ada.tags%s
   --  ada.tags%b
   --  ada.strings.text_buffers%s
   --  ada.strings.text_buffers%b
   --  ada.strings.text_buffers.utils%s
   --  ada.strings.text_buffers.utils%b
   --  system.linux%s
   --  system.multiprocessors%s
   --  system.multiprocessors%b
   --  system.os_constants%s
   --  system.c_time%s
   --  system.c_time%b
   --  system.os_locks%s
   --  system.finalization_primitives%s
   --  system.finalization_primitives%b
   --  system.os_interface%s
   --  system.os_interface%b
   --  system.os_primitives%s
   --  system.os_primitives%b
   --  system.put_images%s
   --  system.put_images%b
   --  ada.streams%s
   --  ada.streams%b
   --  system.file_control_block%s
   --  system.finalization_root%s
   --  system.finalization_root%b
   --  ada.finalization%s
   --  system.file_io%s
   --  system.file_io%b
   --  system.task_info%s
   --  system.task_info%b
   --  system.task_primitives%s
   --  system.interrupt_management%s
   --  system.interrupt_management%b
   --  system.tasking%s
   --  system.task_primitives.operations%s
   --  system.tasking.debug%s
   --  system.tasking.debug%b
   --  system.task_primitives.operations%b
   --  system.tasking%b
   --  ada.text_io%s
   --  ada.text_io%b
   --  system.soft_links.tasking%s
   --  system.soft_links.tasking%b
   --  system.tasking.protected_objects%s
   --  system.tasking.protected_objects%b
   --  protected_example%s
   --  protected_example%b
   --  silver_output_libc%s
   --  silver_io%s
   --  silver_io%b
   --  main%b
   --  END ELABORATION ORDER

end ada_main;
