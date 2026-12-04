from pathlib import Path

base=Path('tmp/scalar-reader-462-preparation')
flat=base/'flat'
typed=base/'typed'
typed.mkdir(exist_ok=True)
spec=(flat/'silver_scalar_expressions.ads').read_text()
body=(flat/'silver_scalar_expressions.adb').read_text()
profile=(flat/'silver_output_profile.adb').read_text()

def once(s,old,new):
    assert s.count(old)==1,(old[:80],s.count(old))
    return s.replace(old,new)

spec=once(spec,'with Silver_Array_Bindings;','with Silver_Array_Bindings;\nwith Silver_Package_Bindings;')
spec=once(spec,'   type Expression_Result is record', '''   --  State identity follows the defining private declaration; the optional
   --  watched object is a writable actual in the unchanged caller frame.
   type Read_Effect is record
      State_Reads : Silver_Package_Bindings.State_Set;
      Watched_Object : Boolean;
   end record;
   No_Reads : constant Read_Effect := (Silver_Package_Bindings.Empty_State_Set, False);
   function Union_Reads (Left, Right : Read_Effect) return Read_Effect is
     ((Silver_Package_Bindings.Union (Left.State_Reads, Right.State_Reads),
       Left.Watched_Object or Right.Watched_Object));

   type Expression_Result is record''')
spec=once(spec,'''      Operands : Operand_Count;
      Static : Boolean;
   end record;
   Invalid : constant Expression_Result := (0, Silver_Scalars.Empty, 0, False);''','''      Operands : Operand_Count;
      Static : Boolean;
      Reads : Read_Effect;
   end record;
   Invalid : constant Expression_Result := (0, Silver_Scalars.Empty, 0, False, No_Reads);''')
spec=once(spec,"and then Literal_Result'Result.Operands = 1);","and then Literal_Result'Result.Operands = 1\n         and then Literal_Result'Result.Reads = No_Reads);")
spec=once(spec,"and then Unary_Result'Result.Operands = Operand.Operands);","and then Unary_Result'Result.Operands = Operand.Operands\n         and then Unary_Result'Result.Reads = Operand.Reads);")
spec=once(spec,"and then Binary_Result'Result.Operands >= Right.Operands);","and then Binary_Result'Result.Operands >= Right.Operands\n         and then Binary_Result'Result.Reads = Union_Reads (Left.Reads, Right.Reads));")
spec=once(spec,"and then Close_Result'Result.Operands = Value.Operands);","and then Close_Result'Result.Operands = Value.Operands\n         and then Close_Result'Result.Reads = Value.Reads);")
body=once(body,'(Attribute_After, Bounds, 1, True);','(Attribute_After, Bounds, 1, True, No_Reads);')
body=once(body,'(Number.After, Checked.Bounds, 1, True)));','(Number.After, Checked.Bounds, 1, True, No_Reads)));')
body=once(body,'Left.Static and then Right.Static)));','Left.Static and then Right.Static, Union_Reads (Left.Reads, Right.Reads))));')
profile=once(profile,'Subscript.Operands + 1, False)))));','Subscript.Operands + 1, False, Subscript.Reads)))));')
# Install the catalog and effect operations in the common owner after its flat
# input types are hoisted; the variable occurrence below then uses Object_Read.
profile=once(profile,'1, Names.Items (Index).Static)','1, Names.Items (Index).Static, Object_Read\n                    (Text, Catalog, Watch, (Names.Items (Index).First, Names.Items (Index).After),\n                     Functions.Integer_Kind, Reference.Qualifier_First /= 0))')
for k,s in [('silver_scalar_expressions.ads',spec),('silver_scalar_expressions.adb',body),('silver_output_profile.adb',profile)]:
    (typed/k).write_text(s)
