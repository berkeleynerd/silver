module

public import Silver.ComposeResultRecords
import all Init.Data.Repr

@[expose] public section

namespace Silver.Compose.ResultRecords
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def candidate : List String := [
  "type", "value_result", "is", "record", "after", ",", "value_first", ":", "literal_position", ";", "minimum_length", ",", "static_length", ":", "capacity_value", ";",
  "dynamic_seen", ",", "nonliteral_seen", ",", "empty_value", ":", "boolean", ";", "reference", ":", "binding_count", ";", "operands", ":", "natural", "range",
  "0", "..", "max_expression_operands", ";", "first_index", ",", "last_index", ":", "scalars", ".", "interval", ";", "reads", ":", "scalar_expressions", ".",
  "read_effect", ";", "end", "record", ";", "invalid_value", ":", "constant", "value_result", ":=", "(", "after", "=>", "0", ",", "value_first",
  "=>", "0", ",", "minimum_length", "=>", "0", ",", "static_length", "=>", "0", ",", "dynamic_seen", "=>", "false", ",", "nonliteral_seen",
  "=>", "false", ",", "empty_value", "=>", "false", ",", "reference", "=>", "0", ",", "operands", "=>", "0", ",", "reads",
  "=>", "scalar_expressions", ".", "no_reads", ",", "first_index", "=>", "scalars", ".", "singleton", "(", "1", ")", ",", "last_index", "=>",
  "scalars", ".", "singleton", "(", "0", ")", ")", ";", "type", "expression_result", "is", "record", "after", ":", "literal_position", ";",
  "minimum_length", ",", "static_length", ":", "capacity_value", ";", "dynamic_count", ":", "operand_count", ";", "named_seen", ",", "empty_value", ":", "boolean", ";",
  "first_index", ",", "last_index", ":", "scalars", ".", "interval", ";", "reads", ":", "scalar_expressions", ".", "read_effect", ";", "end", "record",
  ";", "invalid_expression", ":", "constant", "expression_result", ":=", "(", "after", "=>", "0", ",", "minimum_length", "=>", "0", ",", "static_length",
  "=>", "0", ",", "dynamic_count", "=>", "0", ",", "named_seen", "=>", "false", ",", "empty_value", "=>", "false", ",", "reads",
  "=>", "scalar_expressions", ".", "no_reads", ",", "first_index", "=>", "scalars", ".", "singleton", "(", "1", ")", ",", "last_index", "=>",
  "scalars", ".", "singleton", "(", "0", ")", ")", ";", "type", "expression_state", "is", "record", "position", ":", "literal_position", ";",
  "minimum_length", ",", "static_length", ":", "capacity_value", ";", "dynamic_count", ",", "operands", ":", "operand_count", ";", "depth", ":", "literal_position", ";",
  "named_seen", ",", "need_operand", ",", "complete", ",", "empty_value", ":", "boolean", ";", "first_index", ",", "last_index", ":", "scalars", ".",
  "interval", ";", "reads", ":", "scalar_expressions", ".", "read_effect", ";", "end", "record", ";", "invalid_expression_state", ":", "constant", "expression_state", ":=",
  "(", "position", "=>", "0", ",", "minimum_length", "=>", "0", ",", "static_length", "=>", "0", ",", "dynamic_count", "=>", "0",
  ",", "operands", "=>", "0", ",", "depth", "=>", "0", ",", "named_seen", "=>", "false", ",", "need_operand", "=>", "true",
  ",", "complete", "=>", "false", ",", "empty_value", "=>", "false", ",", "reads", "=>", "scalar_expressions", ".", "no_reads", ",", "first_index",
  "=>", "scalars", ".", "singleton", "(", "1", ")", ",", "last_index", "=>", "scalars", ".", "singleton", "(", "0", ")",
  ")", ";"
]

theorem candidate_checked : Checked candidate := by
  constructor <;> decide +kernel

end Silver.Compose.ResultRecords
