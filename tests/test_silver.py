"""End-to-end regression evidence for the actual SPARK executable."""
from __future__ import annotations

from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import textwrap
import unittest

from scripts.bootstrap import prepare_context
from scripts.platforms import HostLayout, alire_command, native_layout, tool_environment

ROOT = Path(__file__).resolve().parents[1]
HOST = native_layout(ROOT)
SILVER = HOST.compiler / "bin" / "silver"
CANONICAL = b"procedure Main is pragma SPARK_Mode (On); begin null; end Main;"
PROTECTED_CONFIGURATION = (
    b"pragma Profile (Jorvik);\n"
    b"pragma Restrictions (Max_Entry_Queue_Length => 1);\n"
    b"pragma Restrictions (Max_Protected_Entries => 1);\n"
    b"pragma Restrictions (Simple_Barriers);\n"
    b"pragma Restrictions (No_Implicit_Heap_Allocations);\n"
    b"pragma Restrictions (No_Relative_Delay);\n"
    b"pragma Restrictions (No_Dependence => Ada.Calendar);\n"
    b"pragma Restrictions (No_Dependence => Ada.Synchronous_Barriers);\n"
    b"pragma Partition_Elaboration_Policy (Sequential);\n"
)


@contextmanager
def linux_stack(mib: int):
    """Run a stack-sensitive fixture at its recorded Linux soft limit."""
    if not sys.platform.startswith("linux"):
        yield
        return
    import resource
    original = resource.getrlimit(resource.RLIMIT_STACK)
    requested = mib * 1024 * 1024
    if original[1] != resource.RLIM_INFINITY and original[1] < requested:
        raise RuntimeError(f"native stack regressions require a {mib} MiB stack limit")
    resource.setrlimit(resource.RLIMIT_STACK, (requested, original[1]))
    try:
        yield
    finally:
        resource.setrlimit(resource.RLIMIT_STACK, original)


def invoke(*args: str | Path, cwd: Path = ROOT, timeout: int = 120) -> subprocess.CompletedProcess[str]:
    return subprocess.run([str(SILVER), *(str(arg) for arg in args)], cwd=cwd,
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          timeout=timeout)


class SilverIntegrationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if not SILVER.is_file():
            raise RuntimeError("build the actual SPARK compiler before running its tests")

    def setUp(self) -> None:
        self.directory = tempfile.TemporaryDirectory(prefix="silver tests-")
        self.addCleanup(self.directory.cleanup)
        self.source = Path(self.directory.name) / "input.adb"

    def check_source(self, data: bytes, expected: int) -> None:
        self.source.write_bytes(data)
        before = set(HOST.artifacts.glob("program-*"))
        result = invoke("check", self.source)
        self.assertEqual(result.returncode, expected, result.stdout)
        self.assertEqual(self.source.read_bytes(), data, "checking modified author source")
        self.assertEqual(set(HOST.artifacts.glob("program-*")), before,
                         "membership checking created a build workspace")

    def test_catalogue_is_json(self) -> None:
        result = invoke("catalogue")
        self.assertEqual(result.returncode, 0, result.stdout)
        catalogue = json.loads(result.stdout)
        self.assertIsInstance(catalogue, dict)
        self.assertEqual(catalogue, json.loads((ROOT / "catalogue/silver.json").read_text()))
        self.assertEqual(catalogue["profile"], "silver")
        self.assertEqual(catalogue["max_source_bytes"], 4096)
        self.assertEqual(catalogue["procedure_name"], "Main")
        self.assertEqual(catalogue["source_encoding"], "ASCII")
        self.assertEqual(catalogue["whitespace_bytes"], [9, 10, 13, 32])
        self.assertEqual(catalogue["comment_prefix"], "--")
        self.assertEqual(catalogue["comment_end_bytes"], [10, 13])
        self.assertIs(catalogue["comment_ends_at_eof"], True)
        self.assertEqual(catalogue["comment_printable_bytes"], [32, 126])
        self.assertIs(catalogue["comment_tab_allowed"], True)
        self.assertIs(catalogue["ascii_case_insensitive"], True)
        self.assertIs(catalogue["whole_identifier_tokens"], True)
        self.assertEqual(catalogue["allowed_source_bytes"], [9, 10, 13, *range(32, 127)])
        self.assertEqual(catalogue["identifier_bytes"], sorted(b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ_abcdefghijklmnopqrstuvwxyz"))
        self.assertEqual(catalogue["casefold_bytes"], list(bytes(range(256)).lower()))
        self.assertIs(catalogue["additional_constructs"], False)
        self.assertEqual(catalogue["schema_version"], 1)
        constructs = {item["id"]: item for item in catalogue["constructs"]}
        reader = constructs["bounded_line_input"]["conditions"]
        self.assertEqual(reader["operation"], "Silver_IO.Input.Read_Line")
        self.assertEqual((reader["payload_bytes"], reader["attempts_per_call"]), (64, 112))
        self.assertEqual(reader["failure_exit_statuses"], [3, 4])
        self.assertEqual(len(reader["status"]), 7)
        self.assertEqual(constructs["string_literal"]["conditions"]["final_bracket_boundary"],
                         "if a literal's final decoded character is [, its closing quote cannot "
                         "immediately precede an ASCII letter, digit or underscore")
        self.assertIs(constructs["main_procedure"]["conditions"]["declarations_outside_composition"], False)
        self.assertNotIn("additional_declarations", constructs["main_procedure"]["conditions"])
        self.assertEqual(catalogue["max_expression_operands"], 64)
        self.assertEqual(catalogue["max_program_operators"], 63)
        self.assertTrue({"string_expression", "expression_output", "string_choice", "statement_sequence",
                         "length_predicate", "boolean_predicate", "integer_literal",
                         "scalar_integer_literal", "named_integer_constant", "named_integer_variable",
                         "named_boolean_constant", "named_boolean_variable", "boolean_expression",
                         "boolean_assignment", "boolean_comparison", "scalar_function", "scalar_function_call",
                         "scalar_procedure", "scalar_procedure_call", "procedure_runtime_effects",
                         "integer_range_constraint", "named_integer_subtype", "integer_assignment", "integer_expression",
                         "named_integer_array_type", "integer_array_object", "integer_array_read", "integer_array_assignment",
                         "integer_array_bound_query", "integer_array_range",
                         "boolean_array_object", "boolean_array_read", "boolean_array_assignment",
                         "integer_comparison", "scalar_guard_refinement", "integer_image",
                         "for_loop", "character_literal", "named_character_constant",
                         "named_character_variable", "character_expression", "character_assignment",
                         "character_comparison", "string_indexing", "string_element_assignment",
                         "string_slice"} <= set(constructs))
        packages = constructs["bounded_library_packages"]["conditions"]
        self.assertEqual(packages["application_units"],
                         ["one_package_specification", "matching_package_body", "main_body"])
        self.assertEqual(packages["shared_source_byte_budget"], catalogue["max_source_bytes"])
        self.assertEqual(packages["shared_arithmetic_concatenation_operator_budget"],
                         catalogue["max_program_operators"])
        self.assertEqual(packages["minimum_routine_count"], 1)
        self.assertEqual(packages["standard_package_name_exclusions"],
                         ["Boolean", "False", "True", "Integer", "Natural", "Positive",
                          "Short_Short_Integer", "Short_Integer", "Long_Integer",
                          "Long_Long_Integer", "Long_Long_Long_Integer", "Short_Float",
                          "Float", "Long_Float", "Long_Long_Float", "Character",
                          "Wide_Character", "Wide_Wide_Character", "String", "Wide_String",
                          "Wide_Wide_String", "Duration", "Constraint_Error", "Program_Error",
                          "Storage_Error", "Tasking_Error", "Numeric_Error", "ASCII"])
        self.assertEqual(packages["runtime_filename_exclusions"],
                         ["Calendar", "Text_IO", "Directio", "Ioexcept", "Machcode",
                          "Sequenio", "Unchconv", "Unchdeal", "Interfac"])
        self.assertIn("Silver/pinned-toolchain restriction",
                      packages["runtime_filename_exclusion_purpose"])
        self.assertEqual(packages["runtime_operation_hiding"],
                         "Visible declarations and the selected package name hide same-named "
                         "use-visible operations. A qualified call requires a visible runtime package prefix.")
        self.assertEqual(packages["function_calls"],
                         "typed Integer/Boolean expressions throughout existing executable positions, "
                         "local initializers and nested actuals; zero-formal calls omit parentheses; "
                         "no procedure calls from functions")
        self.assertFalse(packages["closed_main_callable_package_values_or_calls"])
        self.assertTrue(packages["closed_main_callable_exported_subtype_marks"])
        self.assertFalse(packages["additional_application_dependencies"])
        self.assertFalse(packages["package_arrays"])
        self.assertTrue(packages["package_io"])
        tasks = constructs["static_protected_task_loops"]["conditions"]
        self.assertEqual(packages["persistent_task_form"], "static_protected_task_loops")
        self.assertEqual(tasks["protected_object_count"], 1)
        self.assertEqual(tasks["worker_counts"], [1, 2])
        self.assertEqual(tasks["operation_counts"], [1, 2])
        self.assertEqual(tasks["operation_formal_count"], 0)
        self.assertEqual(tasks["worker_name_exclusions"], ["Integer", "Boolean", "True", "False"])
        self.assertEqual(tasks["package_context"], [])
        self.assertTrue(tasks["shared_operation_target"])
        self.assertTrue(tasks["each_operation_has_worker"])
        self.assertFalse(tasks["normal_partition_termination"])
        self.assertEqual(tasks["second_operation_alternative"], "protected_entry_barriers")
        self.assertEqual(tasks["worker_body_alternative"], "periodic_protected_worker")
        self.assertEqual(tasks["three_operation_alternative"], "scalar_worker_computation")
        scalar = constructs[tasks["three_operation_alternative"]]["conditions"]
        self.assertEqual(scalar["operation_order"], ["procedure", "entry", "procedure"])
        self.assertEqual(scalar["operation_formals"], [[], ["out Integer"], ["in Integer"]])
        self.assertEqual((scalar["worker_count"], scalar["queue_bound"]), (2, 1))
        self.assertEqual(scalar["worker_calls"], ["receive", "compute", "publish"])
        self.assertFalse(scalar["timed"])
        self.assertFalse(scalar["eventual_service_guaranteed"])
        example = (ROOT / "samples/scalar_worker/protected_example.adb").read_text().lower()
        actual = re.findall(r"[a-z_]+|:=|\S",
                            example[example.index("task body worker"):example.index("end protected_example;")])
        names = {"<same_task_name>": "worker", "<protected_object_name>": "gate",
                 "<request>": "request", "<candidate>": "candidate", "<entry_name>": "take",
                 "<function_name>": "decode", "<publication_name>": "claim"}
        self.assertEqual(actual, [names.get(token, token) for token in catalogue[scalar["worker_body_tokens"]]])
        periodic = constructs[tasks["worker_body_alternative"]]["conditions"]
        self.assertEqual((periodic["timed_worker_count"], periodic["procedure_count"],
                          periodic["timed_target"]), (1, 1, "procedure"))
        peer = periodic["optional_peer"]
        self.assertEqual(peer["requires"], tasks["second_operation_alternative"])
        self.assertEqual((peer["entry_count"], peer["untimed_worker_count"],
                          peer["untimed_target"], peer["worker_order"]), (1, 1, "entry", "either"))
        self.assertFalse(peer["service_after_last_release_guaranteed"])
        self.assertEqual(periodic["runtime_margin_seconds"], 15811200)
        self.assertEqual((periodic["period_ms"]["min"], periodic["period_ms"]["max"]), (1, 2147483647))
        self.assertFalse(periodic["deadline_guarantee"])
        self.assertFalse(periodic["fairness_guarantee"])
        worker = catalogue[periodic["worker_body_tokens"]]
        context = catalogue[periodic["body_context_tokens"]]
        tokens = {"<same_task_name>": "producer", "<period_ms>": "100",
                  "<protected_object_name>": "gate", "<operation_name>": "signal"}
        example = (ROOT / "samples/periodic_worker/protected_example.adb").read_text().lower()
        self.assertEqual(context, ["with", "ada", ".", "real_time", ";"])
        self.assertTrue(example.startswith("with ada.real_time;"))
        actual = re.findall(r"[a-z_]+|[0-9]+|:=|<=|\S",
                            example[example.index("task body"):example.index("end protected_example;")])
        self.assertEqual(actual, [tokens.get(token, token) for token in worker])
        entry = constructs[tasks["second_operation_alternative"]]["conditions"]
        self.assertEqual(entry["package_form"], "static_protected_task_loops")
        self.assertEqual(entry["operation_order"], ["procedure", "entry"])
        self.assertEqual(entry["worker_count"], 2)
        self.assertEqual(entry["parameter_count"], 0)
        self.assertEqual(entry["queue_bound"], 1)
        self.assertFalse(entry["eventual_opening_required"])
        self.assertEqual(catalogue[entry["entry_declaration_tokens"]], ["entry", "<operation_name>", ";"])
        self.assertEqual(catalogue[entry["entry_header_tokens"]],
                         ["entry", "<same_operation_name>", "when", "<private_boolean_name>", "is"])
        compositions = {item["name"]: item for item in catalogue["compositions"]}
        self.assertEqual(set(compositions),
                         {"null", "static_statements", "argument_statements", "static_protected_tasks",
                          "sequential_line_input"})
        self.assertEqual(compositions["null"]["statements"], ["null_statement"])
        self.assertEqual(compositions["null"]["context"], [])
        self.assertEqual(compositions["static_statements"]["statements"], ["statement_sequence"])
        self.assertEqual(compositions["argument_statements"]["statements"], ["statement_sequence"])
        self.assertEqual(compositions["argument_statements"]["path_requirement"],
                         "every invalid-input execution rejects without any output call")
        self.assertEqual(compositions["argument_statements"]["declarative_items"],
                         ["spark_mode_on", "argument_initialization"])
        persistent = compositions["static_protected_tasks"]
        self.assertTrue(persistent["context_is_exact_package_set"])
        self.assertEqual(persistent["context"], ["bounded_library_packages"])
        self.assertEqual(persistent["declarative_items"], ["spark_mode_on"])
        self.assertEqual(persistent["statements"], ["null_statement"])
        self.assertEqual(persistent["package_form"], "static_protected_task_loops")
        self.assertEqual(persistent["library_units"], compositions["static_statements"]["library_units"])
        for identifier in ("runtime_context", "argument_context"):
            context = constructs[identifier]["conditions"]
            for field in ("use_clause", "use_requires_preceding_with", "grouped_packages",
                          "repeated_clauses_and_packages"):
                self.assertTrue(context[field])
            self.assertEqual(context["count"], "one_or_more_within_complete_source_bound")
        for identifier in ("literal_output", "named_output", "concatenated_output",
                           "expression_output", "argument_initialization", "input_guard",
                           "argument_rejection"):
            call = constructs[identifier]["conditions"]
            self.assertFalse(call["qualification_required"])
            self.assertEqual(call["unqualified_requires"],
                             "use clause for Silver_Arguments and input binding not named "
                             "First_Or_Default; later bindings do not hide this initializer"
                             if identifier == "argument_initialization" else
                             "use clause for operation package and no local same-name binding")
            if identifier in ("input_guard", "argument_rejection"):
                self.assertFalse(call["parentheses"])
            else:
                self.assertEqual(call["parameter_associations"], ["positional", "named"])
                self.assertEqual(call["formal_parameter"],
                                 "Default" if identifier == "argument_initialization" else "Item")
        for identifier in ("literal_output", "named_output", "concatenated_output", "expression_output"):
            self.assertEqual(constructs[identifier]["conditions"]["operations"],
                             ["Silver_IO.Put_Line", "Silver_IO.Put"])
        self.assertEqual(catalogue["output"]["operations"], ["Silver_IO.Put_Line", "Silver_IO.Put"])
        self.assertEqual(catalogue["output"]["appended_bytes"],
                         {"Silver_IO.Put_Line": [10], "Silver_IO.Put": []})
        self.assertTrue(catalogue["output"]["flush_empty_output"])
        self.assertTrue(constructs["argument_initialization"]["conditions"]
                        ["own_binding_hides_unqualified_call"])
        sequence = constructs["statement_sequence"]["conditions"]
        self.assertEqual(sequence["minimum"], 1)
        self.assertEqual(sequence["items"], ["null_statement", "character_assignment", "string_element_assignment",
                                         "string_assignment", "integer_assignment", "boolean_assignment",
                                         "scalar_procedure_call",
                                         "integer_array_assignment", "boolean_array_assignment", "expression_output",
                                         "string_choice", "argument_rejection", "for_loop", "integer_array_iteration"])
        self.assertEqual(sequence["argument_rejection_context"],
                         "argument shell or the ordinary statement region of a local or package procedure")
        self.assertFalse(sequence["output_required"])
        self.assertTrue(sequence["repeated_choices"])
        choice = constructs["string_choice"]["conditions"]
        for arm in ("then", "elsif", "else"):
            self.assertEqual(choice[arm], ["statement_sequence"])
        self.assertEqual(choice["condition"], "boolean_predicate")
        self.assertTrue(choice["nested_equality_conditionals"])
        self.assertEqual(choice["path_join"], "interval hull and guaranteed invalid-input rejection intersection")
        self.assertTrue(choice["else_optional"])
        self.assertEqual(choice["elsif_count"], "finite_within_complete_source_bound")
        self.assertEqual(choice["nesting"], "finite_within_complete_source_bound")
        initializers = constructs["named_string_variable"]["conditions"]["initializer"]
        self.assertEqual(initializers, ["string_expression"])
        for name, composition in compositions.items():
            if name == "null":
                continue
            self.assertEqual(composition["context_is_exact_package_set"],
                             name in {"argument_statements", "static_protected_tasks",
                          "sequential_line_input"})
            if name == "sequential_line_input":
                self.assertEqual(composition["context"], ["line_input_context"])
                self.assertEqual(composition["declarative_items"], ["spark_mode_on"])
                self.assertIn("bounded_line_input", composition["statements"])
                self.assertTrue(composition["restrictions"]["distinct_actuals"])
                self.assertEqual(composition["restrictions"]["minimum_syntactic_reads"], 1)
                self.assertEqual(composition["library_units"],
                                 compositions["static_statements"]["library_units"] +
                                 ["silver_io-input.ads", "silver_io-input.adb", "silver_input_libc.ads"])
                context = constructs["line_input_context"]["conditions"]
                self.assertEqual(catalogue[context["tokens"]], ["with", "silver_io", ".", "input", ";"])
                self.assertEqual(catalogue[composition["tokens"]][:5], catalogue[context["tokens"]])
                self.assertEqual(catalogue[composition["restrictions"]["read"]],
                                 ["silver_io", ".", "input", ".", "read_line", "(", "<buffer>",
                                  ",", "<length>", ",", "<status>", ")", ";"])
                continue
            if name == "static_protected_tasks":
                # Its only declarative item is the required pragma.
                self.assertNotIn("declaration_list", composition)
                self.assertNotIn("optional_context", composition)
                continue
            if name == "static_statements":
                self.assertEqual(composition["optional_context"], ["argument_context"])
            declarations = composition["declaration_list"]
            self.assertEqual(declarations["items"],
                             ["named_string_constant", "named_string_variable", "named_integer_constant",
                              "named_integer_variable", "named_boolean_constant", "named_boolean_variable",
                              "named_integer_subtype", "named_integer_array_type", "integer_array_object", "boolean_array_object",
                              "named_character_constant", "named_character_variable", "scalar_function",
                              "scalar_procedure"])
            self.assertEqual(declarations["minimum"], 0)
            self.assertEqual(declarations["count"], "finite_within_complete_source_bound")
            self.assertEqual(declarations["initializers"], [*initializers, "integer_expression", "boolean_expression",
                                                          "explicit_integer_array_aggregate", "explicit_boolean_array_aggregate", "character_expression"])
            self.assertIn(composition["tokens"], catalogue)
        for key in ("dynamic_source", "mutable_source", "self_assignment", "snapshot_semantics",
                    "constant_to_constant_initialization"):
            self.assertIs(constructs["string_copy"]["conditions"][key], True)
        for obsolete in ("named_tokens", "assignment_one_tokens", "assignment_two_tokens",
                         "result_one_tokens", "result_two_tokens"):
            self.assertNotIn(obsolete, catalogue)
        expression = constructs["string_expression"]["conditions"]
        self.assertEqual((expression["min_operands"], expression["max_operands"]), (1, 64))
        self.assertEqual(expression["max_dynamic_references"], 64)
        self.assertIs(expression["parenthesized_subexpressions"], True)
        self.assertEqual(expression["program_operator_budget"], 63)
        self.assertEqual(expression["positions"],
                         ["initializer", "assignment_rhs", "comparison_operand", "output"])
        for name in ("named_string_constant", "named_string_variable"):
            conditions = constructs[name]["conditions"]
            self.assertIs(conditions["initializer_expressions"], True)
            self.assertEqual(conditions["initializer_capacity"], 4096)
            self.assertIs(conditions["later_guards_justify_initializers"], False)
            self.assertEqual(conditions["initializer_image_length"],
                             "non-input minimum and maximum must agree; Image captures the actual "
                             "returned or earlier scalar value, using sound initializer intervals "
                             "and retaining exact call-free singleton precision")
        for name in ("named_integer_constant", "named_integer_variable"):
            self.assertEqual(constructs[name]["conditions"]["initializer_visibility"],
                             "earlier initialized Integer objects and per-cell array intervals, plus "
                             "visible earlier typed functions under the caller-frame rules; "
                             "no self, forward or cyclic reference")
        for name in ("named_integer_constant", "named_integer_variable",
                     "named_boolean_constant", "named_boolean_variable"):
            self.assertIn("function/procedure", constructs[name]["conditions"]["declaration_context"])
        for kind, atom_field, atom in (
            ("integer", "operand_kinds", "immutable nonstatic Integer in formal in a function or procedure body"),
            ("boolean", "primaries", "immutable Boolean in formal in a function or procedure body"),
        ):
            conditions = constructs[kind + "_expression"]["conditions"]
            self.assertIn(atom, conditions[atom_field])
            self.assertIn("procedure_" + kind + "_input_actual", conditions["positions"])
            self.assertIn("procedure_" + kind + "_output_initializer", conditions["positions"])
        equality = constructs["string_equality"]["conditions"]
        self.assertEqual(equality["operands"], ["string_expression", "string_expression"])
        self.assertIs(equality["at_least_one_bound_name_or_image_across_operands"], True)
        self.assertIs(equality["both_operands_independently_bounded"], True)
        self.assertEqual(equality["inequality_operator"], "/=")
        self.assertTrue(equality["true_equality_refines_length_intervals"])
        self.assertFalse(equality["false_equality_implies_length_inequality"])
        length = constructs["length_predicate"]["conditions"]
        self.assertEqual(length["operators"], ["=", "/=", "<", "<=", ">", ">="])
        self.assertEqual(length["right"], ["integer_literal", "initialized_name Length attribute"])
        self.assertTrue(length["fixed_bounds_survive_assignment"])
        boolean = constructs["boolean_predicate"]["conditions"]
        self.assertEqual(boolean["chains"], ["and then", "or else", "and", "or", "xor"])
        self.assertTrue(boolean["mixed_operators_require_parentheses"])
        self.assertEqual(boolean["not_operand"],
                         ["input_guard", "parenthesized_condition", "boolean_literal", "boolean_name",
                          "boolean_array_read", "boolean_function_call"])
        self.assertTrue(boolean["boolean_literals"])
        self.assertTrue(boolean["eager_operators"])
        for identifier in ("boolean_expression", "boolean_predicate"):
            self.assertEqual(constructs[identifier]["conditions"]["xor_operands"],
                             'neither operand may contain xor; String/Character literals, comments and identifier substrings do not count; independent xor expressions remain permitted')
        numeral = constructs["integer_literal"]["conditions"]
        self.assertEqual(numeral["value_range"], [0, 4096])
        self.assertEqual(numeral["forms"], ["decimal", "based"])
        self.assertEqual(numeral["based_range"], [2, 16])
        self.assertEqual(numeral["based_delimiters"], ["#", ":"])
        self.assertEqual(numeral["exponent_range"], [0, 4096])
        for key in ("matching_delimiters_required", "leading_zeroes", "overflow_safe"):
            self.assertTrue(numeral[key])
        for key in ("negative_exponent", "fractions", "unary_signs"):
            self.assertFalse(numeral[key])
        scalar_literal = constructs["scalar_integer_literal"]["conditions"]
        self.assertEqual(scalar_literal["magnitude_range"], [0, 2147483648])
        self.assertEqual(scalar_literal["resulting_scalar_range"], [-2147483648, 2147483647])
        self.assertEqual(scalar_literal["exponent_range"], [0, 4096])
        scalar = constructs["integer_expression"]["conditions"]
        self.assertEqual(scalar["binary_operators"], ["+", "-", "*", "/", "mod", "rem"])
        self.assertFalse(scalar["binary_operations_fully_parenthesized"])
        self.assertEqual(scalar["unary_operators"], ["+", "-", "abs"])
        self.assertEqual(scalar["ungrouped_sign_operand"],
                         "the whole first multiplying term, including a name, group or abs factor")
        self.assertEqual(scalar["absolute_value_overflow"],
                         "a nonempty interval containing minimum Integer is excluded")
        self.assertEqual(scalar["empty_operand_identities"],
                         "if either operand interval is empty, reject multiplication when either "
                         "interval contains zero and mod/rem when the divisor interval contains "
                         "1 or -1; divisor-zero rejection comes first; prevents pinned frontend "
                         "static-fold failures")
        self.assertEqual(scalar["scalar_guards_refine_intervals"],
                         "selected scalar_guard_refinement only")
        self.assertIn("integer_image", expression["operand_kinds"])
        self.assertIn("string_slice", expression["operand_kinds"])
        self.assertIn("string_slice", constructs["string_concatenation"]["conditions"]["operand_kinds"])
        self.assertEqual(constructs["integer_image"]["conditions"]["length_range"], [2, 11])
        loop = constructs["for_loop"]["conditions"]
        self.assertEqual(loop["bound_visibility"],
                         "initialized Integer objects and mutable-array components, static Integer-array "
                         "bounds queries, typed function results and differently named enclosing indexes "
                         "and elements; constant-object or read-only-formal component reads excluded "
                         "recursively through nested actuals")
        slices = constructs["string_slice"]["conditions"]
        self.assertEqual(slices["endpoint_separation"],
                         "b-c <= 2147483647, computed in wide arithmetic before every consumer; "
                         "avoids signed endpoint subtraction overflow in pinned native equality")
        self.assertEqual(slices["guarded_endpoints"],
                         "both endpoints Ada-static inside if/elsif/else regions including conditions "
                         "and argument-shell guards, or after any and/or/xor token since the preceding "
                         "semicolon; tokens in comments and String/Character literals ignored; calls "
                         "remain nonstatic even with singleton results; prevents conditional frontend "
                         "slice failures")
        self.assertEqual(loop["directions"], ["forward", "reverse"])
        self.assertTrue(loop["index_immutable"])
        self.assertFalse(loop["iteration_enumeration_required"])
        rejection = constructs["argument_rejection"]["conditions"]
        self.assertTrue(rejection["returns"])
        self.assertTrue(rejection["failure_status_sticky"])
        self.assertFalse(rejection["provides_validity_fact"])
        self.assertEqual(expression["max_result_bytes"], 4096)
        self.assertIs(constructs["string_assignment"]["conditions"]["output_must_reference_result"], False)
        self.assertIs(choice["assignments_preserve_each_target_bounds"], True)
        capacity = constructs["capacity_guard"]["conditions"]
        self.assertEqual(capacity["capacity_range"], [0, 4096])
        self.assertEqual(capacity["capacity_literal_syntax"], "integer_literal")
        self.assertEqual(capacity["condition"], "length_predicate")
        validity = constructs["input_guard"]["conditions"]
        self.assertEqual(constructs["input_guard"]["ada_kind"], "function_call")
        self.assertEqual(validity["context"],
                         "Boolean predicate primary in the argument shell or the ordinary "
                         "statement region of a local or package procedure")
        self.assertFalse(validity["required"])
        self.assertEqual(validity["count"], "finite_within_complete_source_bound")
        self.assertEqual(constructs["string_literal"]["conditions"]["quote_escape"], '\"\"')
        self.assertEqual(catalogue["null_tokens"], ["procedure", "main", "is", "pragma",
                         "spark_mode", "(", "on", ")", ";", "begin", "null",
                         ";", "end", "main", ";"])
        self.assertEqual(catalogue["output_tokens"], ["<context_clauses>", "procedure",
                         "main", "is", "pragma", "spark_mode", "(", "on", ")", ";",
                         "<declarations>", "begin", "<statements>", "end", "main", ";"])
        self.assertEqual(catalogue["argument_tokens"],
                         ["<context_clauses>", "procedure", "main", "is", "pragma", "spark_mode", "(", "on", ")", ";",
                          "<argument_declaration>", "<declarations>", "begin", "<statements>",
                          "end", "main", ";"])
        self.assertEqual(catalogue[tasks["worker_declaration_tokens"]], ["task", "<task_name>", ";"])
        self.assertEqual(catalogue[tasks["worker_body_tokens"]],
                         ["task", "body", "<same_task_name>", "is", "begin", "loop", "<protected_object_name>",
                          ".", "<operation_name>", ";", "end", "loop", ";", "end", "<same_task_name>", ";"])
        self.assertEqual(catalogue[persistent["tokens"]],
                         ["with", "<package_name>", ";", *catalogue["null_tokens"]])
        self.assertEqual(constructs["scalar_function"]["ada_kind"],
                         "subprogram_body_or_expression_function_declaration")
        function = constructs["scalar_function"]["conditions"]
        self.assertEqual(function["body_forms"],
                         ["block_body_with_terminal_return", "expression_function_is_parenthesized_result"])
        self.assertIn("actual Ada is (typed result)", function["expression_body"])
        self.assertIn("mandatory termination, including unused definitions", function["expression_body"])
        call = constructs["scalar_function_call"]["conditions"]
        self.assertEqual(constructs["scalar_function_call"]["ada_kind"], "function_call")
        self.assertFalse(call["ada_static"])
        self.assertIn("complete declared result subtype interval", call["integer_result"])
        self.assertIn("one function application is one enclosing scalar leaf", call["operand_accounting"])
        self.assertIn("independent 64-operand cap", call["operand_accounting"])
        self.assertIn("no separate call-depth cap", call["operand_accounting"])
        self.assertIn("every nesting level", call["actual_state"])
        self.assertIn("propagate restrictions through every nested actual", call["array_read_modes"])
        self.assertIn("selector labels are not object reads", call["effects"])
        self.assertIn("scalar_function_call with Integer result", scalar["operand_kinds"])
        self.assertIn("scalar_function_call with Boolean result",
                      constructs["boolean_expression"]["conditions"]["primaries"])
        self.assertIn("per-cell admission intervals",
                      constructs["integer_array_object"]["conditions"]["initializer_values"])
        self.assertIn("immutable Integer interval objects refine uniformly",
                      constructs["scalar_guard_refinement"]["conditions"]["immutable_declarations"])
        self.assertIn("every out formal remains unreadable throughout the complete prefix",
                      constructs["scalar_procedure"]["conditions"]["prefix_inputs"])
        self.assertIn("calls permitted; fresh concrete snapshots per invocation",
                      packages["local_initialization"])
        self.assertIn("no calls or executable elaboration sequence", packages["initialization"])
        self.assertNotIn("guarded_argument_tokens", catalogue)
        grammar_words = {
            token for key, tokens in catalogue.items()
            if key.endswith("_tokens") and key != "word_tokens" and isinstance(tokens, list)
            for token in tokens if re.fullmatch(r'[a-z][a-z0-9_]*', token)
        }
        # Boolean and callable words are represented by construct conditions
        # rather than the top-level token templates.
        grammar_words |= {"boolean", "true", "false", "xor", "function", "return", "out"}
        self.assertEqual(set(catalogue["word_tokens"]), grammar_words)
        self.assertEqual(len(catalogue["word_tokens"]), len(grammar_words))

    def test_named_integer_array_catalogue_contract(self) -> None:
        result = invoke("catalogue")
        self.assertEqual(result.returncode, 0, result.stdout)
        catalogue = json.loads(result.stdout)
        constructs = {item["id"]: item["conditions"] for item in catalogue["constructs"]}
        array_type = constructs["named_integer_array_type"]
        self.assertEqual(array_type["dimensions"], 1)
        self.assertEqual(array_type["index_endpoint_range"], [-2147483648, 2147483647])
        self.assertEqual(array_type["length_range"], [1, 2048])
        self.assertIn("even for unused declarations", array_type["length_calculation"])
        self.assertIn("distinct declarations remain distinct", array_type["type_identity"])
        self.assertIn("no collective formal-cell charge", array_type["length_limit_purpose"])
        for excluded in ("dynamic_bounds", "null_arrays", "unconstrained_arrays",
                         "component_constraints", "subprogram_local_types"):
            self.assertIs(array_type[excluded], False)

        array_object = constructs["integer_array_object"]
        self.assertIs(array_object["named_types"], True)
        self.assertEqual(array_object["attributes"], ["First", "Last", "Length", "Range"])
        self.assertIn("no subprogram-local array objects", array_object["declaration_context"])
        self.assertIn("immutable named Integer-array in formal",
                      constructs["integer_array_read"]["prefix"])
        self.assertIn("full declared component interval",
                      constructs["integer_array_read"]["formal_read_interval"])
        self.assertIs(constructs["integer_array_read"]["ada_static"], False)
        self.assertIn("array in formals and their components are immutable",
                      constructs["integer_array_assignment"]["target"])

        query = constructs["integer_array_bound_query"]
        self.assertEqual(query["attributes"], ["First", "Last", "Length"])
        self.assertEqual(query["results"],
                         {"First": "L", "Last": "H", "Length": "H - L + 1 computed in wide arithmetic"})
        self.assertIs(query["ada_static"], True)
        self.assertEqual((query["operand_count"], query["operator_count"]), (1, 0))
        self.assertIs(query["synthetic_bound_arithmetic_uses_operator_budget"], False)
        for excluded in ("explicit_dimension", "boolean_arrays", "component_prefixes"):
            self.assertIs(query[excluded], False)
        self.assertIn("integer_array_bound_query",
                      constructs["integer_expression"]["operand_kinds"])
        array_range = constructs["integer_array_range"]
        self.assertIn("complete counted-loop range only", array_range["position"])
        self.assertIn("not a scalar expression", array_range["position"])
        self.assertIs(array_range["explicit_dimension"], False)
        self.assertIs(array_range["boolean_arrays"], False)
        self.assertIn("Range attribute", constructs["for_loop"]["range_alternative"])
        self.assertIn("named or anonymous constant Main", constructs["integer_array_iteration"]["iterable"])

        for kind in ("function", "procedure"):
            callable_rules = constructs["scalar_" + kind]
            self.assertIn("scalar/array formals may mix", callable_rules["array_in_formal_type"])
            self.assertIn("full declared interval", callable_rules["array_formal_domain"])
            self.assertIn("no array or component writes", callable_rules["array_formal_domain"])
            actual = constructs["scalar_" + kind + "_call"]["array_actual"]
            self.assertIn("exactly the same positive source type-declaration identity", actual)
            self.assertIn("anonymous arrays excluded", actual)
            self.assertIn("repeated read-only inputs and earlier-callee forwarding permitted", actual)
        self.assertEqual(constructs["scalar_function_call"]["array_actual"],
                         constructs["scalar_procedure_call"]["array_actual"])
        # Existing anonymous Boolean arrays do not gain named types or attributes.
        self.assertIs(constructs["boolean_array_object"]["named_types"], False)
        self.assertNotIn("boolean_array_bound_query", constructs)
        self.assertEqual(catalogue["max_source_bytes"], 4096)

    def test_accepted_lexical_forms(self) -> None:
        cases = {
            "original": (ROOT / "samples/null.adb").read_bytes(),
            "compact": CANONICAL,
            "case": CANONICAL.upper(),
            "mixed_case": b"PrOcEdUrE mAiN iS pRaGmA SpArK_MoDe(oN);bEgIn NuLl;eNd MAIN;",
            "crlf": b"\t\r\n" + CANONICAL.replace(b" ", b"\r\n\t") + b"\r\n",
            "comments": b"-- preface\r\nprocedure-- separated\nMain is\rpragma SPARK_Mode-- mode\n(On);begin null;end Main;-- at EOF",
            "comment_punctuation": CANONICAL + b' -- "pragma Assume(False);" -- extra null;\t',
            "size_limit": CANONICAL + b" " * (4096 - len(CANONICAL)),
            "size_limit_comment": CANONICAL + b"--" + b"x" * (4094 - len(CANONICAL)),
        }
        for name, data in cases.items():
            with self.subTest(name=name):
                self.check_source(data, 0)

    def test_excluded_constructs_and_boundaries(self) -> None:
        cases = {
            "empty": b"",
            "oversize": CANONICAL + b" " * (4097 - len(CANONICAL)),
            "keyword_prefix": b"x" + CANONICAL,
            "keyword_suffix": CANONICAL.replace(b"procedure", b"procedurex"),
            "joined_words": CANONICAL.replace(b"Main is", b"Mainis"),
            "identifier_underscore": CANONICAL.replace(b"Main", b"Main_", 1),
            "identifier_digit": CANONICAL.replace(b"Main", b"Main1", 1),
            "different_name": CANONICAL.replace(b"Main", b"Other"),
            "missing_end_name": CANONICAL.replace(b"end Main", b"end"),
            "mismatched_end": CANONICAL.replace(b"end Main", b"end Other"),
            "additional_null": CANONICAL.replace(b"null;", b"null; null;"),
            "additional_unit": CANONICAL + b"\n" + CANONICAL,
            "context_clause": b"with Ada.Text_IO;\n" + CANONICAL,
            "additional_pragma": CANONICAL.replace(b"begin", b"pragma Assert (True); begin"),
            "mode_off": CANONICAL.replace(b"(On)", b"(Off)"),
            "proof_annotation": CANONICAL.replace(b"begin", b"pragma Assume (True); begin"),
            "declaration": CANONICAL.replace(b"begin", b"X : Integer := 0; begin"),
            "comment_consumes_source": b"--" + CANONICAL,
            "single_dash": b"-" + CANONICAL,
            "truncated": CANONICAL[:-1],
            "trailing_token": CANONICAL + b" null;",
        }
        for name, data in cases.items():
            with self.subTest(name=name):
                self.check_source(data, 2)

    def test_excluded_bytes_including_inside_comments(self) -> None:
        for byte in (0, 1, 11, 12, 31, 127, 128, 195, 255):
            for where in ("prefix", "comment"):
                with self.subTest(byte=byte, where=where):
                    data = bytes([byte]) + CANONICAL if where == "prefix" else CANONICAL + b"--" + bytes([byte])
                    self.check_source(data, 2)
        self.check_source(b"\xef\xbb\xbf" + CANONICAL, 2)

    def test_file_errors(self) -> None:
        result = invoke("check", Path(self.directory.name) / "missing.adb")
        self.assertEqual(result.returncode, 3, result.stdout)
        result = invoke("check", self.directory.name)
        self.assertEqual(result.returncode, 3, result.stdout)
        self.source.write_bytes(CANONICAL)
        self.source.chmod(0)
        try:
            if os.geteuid() != 0:
                result = invoke("check", self.source)
                self.assertEqual(result.returncode, 3, result.stdout)
        finally:
            self.source.chmod(0o600)

    def test_command_usage_errors(self) -> None:
        for args in ((), ("unknown",), ("check",), ("compile",), ("run",),
                     ("catalogue", "extra"), ("catalogue", "--"),
                     ("check", "samples/null.adb", "extra"),
                     ("check", "samples/null.adb", "--"),
                     ("compile", "samples/null.adb", "--"),
                     ("compile", "samples/null.adb", "--", "value"),
                     ("run", "samples/null.adb", "value"),
                     ("run", "samples/null.adb", "-value")):
            with self.subTest(args=args):
                result = invoke(*args)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn("Usage:", result.stdout)
                self.assertNotIn("Executable:", result.stdout)

    def test_excluded_source_never_proceeds_to_compilation(self) -> None:
        self.source.write_bytes(CANONICAL.replace(b"null;", b"raise Program_Error;"))
        before = set(HOST.artifacts.glob("program-*"))
        result = invoke("compile", self.source)
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertNotIn("Executable:", result.stdout)
        created = set(HOST.artifacts.glob("program-*")) - before
        self.assertEqual(created, set(), "excluded source created a workspace")
        for workspace in created:
            self.assertFalse(list(workspace.rglob("*.spark")), "excluded source reached proof")
            self.assertFalse((workspace / "bin/main").exists(), "excluded source was compiled")

    def test_run_preserves_the_admitted_source(self) -> None:
        # Includes filename punctuation, maximum source length and nontrivial
        # lexical variation: these must survive admission/proof/build unchanged.
        variant = b"-- leading comment\r\n" + CANONICAL.upper() + b"--"
        variant += b"x" * (4096 - len(variant))
        source = Path(self.directory.name) / "input ' with spaces.adb"
        source.write_bytes(variant)
        before = set(HOST.artifacts.glob("program-*"))
        # Paths are anchored to the compiled installation, even when
        # the caller has a separate tree resembling that installation.
        foreign = Path(self.directory.name) / "foreign"
        foreign.mkdir(exist_ok=True)
        planted = foreign / HOST.alr.relative_to(ROOT)
        planted.parent.mkdir(parents=True, exist_ok=True)
        planted.write_text("#!/bin/sh\nexit 99\n")
        planted.chmod(0o755)
        result = invoke("run", source, cwd=foreign)
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("Execution completed successfully.", result.stdout)
        self.assertFalse((foreign / ".silver").exists())
        match = re.search(r"^Executable: (.+)$", result.stdout, re.MULTILINE)
        self.assertIsNotNone(match, result.stdout)
        executable = Path(match.group(1))
        if not executable.is_absolute():
            executable = ROOT / executable
        self.assertTrue(executable.is_file(), result.stdout)
        execution = subprocess.run([str(executable)], timeout=10, capture_output=True)
        self.assertEqual(execution.returncode, 0, execution.stderr)
        self.assertEqual(execution.stdout, b"")
        self.assertEqual(source.read_bytes(), variant)
        created = set(HOST.artifacts.glob("program-*")) - before
        self.assertEqual(len(created), 1, result.stdout)
        workspace = created.pop()
        snapshots = [path for path in workspace.rglob("*.adb")
                     if path.read_bytes() == variant]
        self.assertEqual(len(snapshots), 1, "missing or ambiguous byte-identical snapshot")
        projects = list(workspace.glob("*.gpr"))
        self.assertEqual(len(projects), 1)
        self.assertIn(snapshots[0].name, projects[0].read_text())
        reports = list(workspace.rglob("gnatprove.sarif"))
        self.assertEqual(len(reports), 1)
        from scripts.check_evidence import audit_reports
        statistics = audit_reports(reports[0].parent, {snapshots[0].stem}, indexed_main=True)
        self.assertEqual(statistics["units"], 1)
        self.assertEqual(statistics["proof_checks"], 0)
        shutil.rmtree(workspace)

    def test_tool_failures_and_source_changes_do_not_report_success(self) -> None:
        # Only the external tool is replaced. The real SPARK CLI executes all
        # admission, snapshot, error-handling and evidence-validation code.
        sandbox = (Path(self.directory.name) / "checkout ' \" $literal; `x` café").resolve()
        sandbox.mkdir()
        fixture_host = HostLayout(sandbox, HOST.key)
        (sandbox / "src").symlink_to(ROOT / "src", target_is_directory=True)
        shutil.copyfile(ROOT / "silver.gpr", sandbox / "silver.gpr")
        (sandbox / "proof").mkdir()
        shutil.copyfile(ROOT / "proof/silver_proof_containers.gpr",
                        sandbox / "proof/silver_proof_containers.gpr")
        shutil.copyfile(ROOT / "alire.toml", sandbox / "alire.toml")
        prepare_context(fixture_host)
        # Compile the unchanged implementation with fixture-specific paths.
        # The production binary has no caller-controlled tool override.
        build = subprocess.run(alire_command(HOST, "exec", "--", "gprbuild", "-P",
                               sandbox / "silver.gpr", "-XSILVER_HOST=" + HOST.key, "-p", "silver.adb"),
                               cwd=HOST.context, env=tool_environment(HOST),
                               capture_output=True, text=True, timeout=120)
        self.assertEqual(build.returncode, 0, build.stdout + build.stderr)
        fixture_silver = fixture_host.compiler / "bin/silver"
        alr = sandbox / HOST.alr.relative_to(ROOT)
        alr.parent.mkdir(parents=True)
        context = sandbox / HOST.context.relative_to(ROOT)
        context.mkdir(parents=True, exist_ok=True)
        settings = sandbox / HOST.alire_settings.relative_to(ROOT)
        settings.mkdir(parents=True, exist_ok=True)
        protected_settings = [sandbox / relative for relative in (
            "inherited-settings/config.toml", "inherited-legacy-settings/config.toml",
            "alire/config.toml")]
        for path in protected_settings:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"settings outside the selected host must remain unchanged")
        alr.write_text("#!" + sys.executable + "\n" + textwrap.dedent('''\
            import json
            import os
            from pathlib import Path
            import shutil
            import sys
            # The shell must enter the host context before starting Alire:
            # its Early_Load runs before command-line -s/-C processing.
            sandbox = Path(__file__).resolve().parents[4]
            mode = (sandbox / "scenario").read_text()
            key = Path(__file__).resolve().parents[2].name
            expected_settings = sandbox / ".tools" / key / "alire/settings"
            expected_context = sandbox / ".silver" / key / "toolchain"
            settings = Path(os.environ.get("ALIRE_SETTINGS_DIR", "."))
            if not settings.is_absolute() or settings.resolve() != expected_settings or not settings.is_dir():
                raise SystemExit("Alire startup settings did not preserve the exact sandbox path")
            overrides = {"ALR_CONFIG", "GPR_CONFIG", "GPR_PROJECT_PATH", "GPR_PROJECT_PATH_FILE", "ADA_PROJECT_PATH"}
            if overrides.intersection(os.environ):
                raise SystemExit("Alire inherited tool configuration overrides")
            if Path.cwd() != expected_context:
                raise SystemExit("Alire started outside the isolated host context")
            if "-s" in sys.argv:
                if Path(sys.argv[sys.argv.index("-s") + 1]).resolve() != expected_settings:
                    raise SystemExit("Alire -s did not preserve the exact sandbox path")
            # Alire changes the child tool's cwd before resolving -P. The
            # real driver must supply a project path valid from that context.
            if "-C" in sys.argv:
                context = Path(sys.argv[sys.argv.index("-C") + 1])
                if context.resolve() != expected_context:
                    raise SystemExit("Alire -C did not select the sandbox host context")
                os.chdir(context)
            project = Path(sys.argv[sys.argv.index("-P") + 1])
            if not project.is_file():
                raise SystemExit("driver project path is invalid after Alire -C")
            (sandbox / "routing_checked").write_text(str(project.resolve()))
            snapshot = project.parent / "main.adb"
            proving = any(Path(argument).name == "gnatprove" for argument in sys.argv)
            configuration = project.parent / "ravenscar.adc"
            if mode.startswith("ravenscar_"):
                if 'for Global_Configuration_Pragmas use "ravenscar.adc";' not in project.read_text():
                    raise SystemExit("protected project did not select ravenscar.adc")
                if configuration.read_bytes() != (sandbox / "expected-ravenscar.adc").read_bytes():
                    raise SystemExit("protected tool received the wrong configuration")
                if proving:
                    shutil.copytree(sandbox / "protected-reports", project.parent / "obj/gnatprove")
                    if mode == "ravenscar_missing_after_proof":
                        configuration.unlink()
                    raise SystemExit(0)
            if proving:
                if mode == "tool_failure":
                    raise SystemExit(1)
                if mode == "missing_report":
                    raise SystemExit(0)
                report = {"progress": "PROGRESS_PROOF", "stop_reason": "STOP_REASON_NONE",
                          "spark": {" 1": "all"}, "flow": [], "proof": [], "warn_error": [],
                          "skip_flow_proof": [], "skip_proof": [], "pragma_assume": []}
                if mode == "flow_only":
                    report["progress"] = "PROGRESS_FLOW"
                if mode == "outside_spark":
                    report["spark"][" 1"] = "spec"
                if mode == "extra_entity":
                    report["spark"][" 2"] = "all"
                if mode == "unproved":
                    report["proof"] = [{"severity": "medium", "how_proved": "unproved"}]
                if mode == "nonempty_flow":
                    report["flow"] = [{"severity": "medium", "how_proved": "flow"}]
                if mode == "skipped_flow":
                    report["skip_flow_proof"] = [1]
                if mode == "stopped":
                    report["stop_reason"] = "STOP_REASON_ERROR"
                if mode == "skipped":
                    report["skip_proof"] = [1]
                if mode == "assumption":
                    report["pragma_assume"] = [1]
                if mode == "warning":
                    report["warn_error"] = [{"severity": "warning"}]
                target = project.parent / "obj/gnatprove/main~1.spark"
                if mode == "unindexed_report":
                    target = target.with_name("main.spark")
                target.parent.mkdir(parents=True)
                if mode in ("large_report", "maximum_report", "oversized_report", "large_rejected"):
                    # Non-whitespace padding BEFORE the recognized fields
                    # exercises both compaction and the entire prefix scan.
                    size = 20000 if mode == "large_report" else 262144
                    if mode == "oversized_report":
                        size += 1
                    if mode == "large_rejected":
                        report["skip_flow_proof"] = [1]
                    report = {"padding": "", **report}
                    report["padding"] = "x" * (size - len(json.dumps(report)))
                encoded = json.dumps(report)
                if mode == "null_raw_report_limit":
                    # A duplicate section with a large tree distinguishes raw
                    # null-policy input from projected application input. The
                    # raw recognizer must retain its 256 KiB rejection.
                    extra = json.dumps({"proof": [{"check_tree": {"reason": "x" * 300000}}]})
                    encoded = encoded[:-1] + "," + extra[1:]
                target.write_text(encoded)
                if mode == "source_changed_during_proof":
                    snapshot.write_text("source changed by external tool")
            else:
                (sandbox / "build_invoked").touch()
                if mode == "build_failure":
                    raise SystemExit(1)
                if mode == "source_changed_during_build":
                    snapshot.write_text("source changed by external tool")
                executable = project.parent / "bin/main"
                executable.parent.mkdir(parents=True, exist_ok=True)
                executable.write_text("#!/bin/sh\\nexit " + ("9" if mode == "run_failure" else "0") + "\\n")
                executable.chmod(0o755)
                if mode == "ravenscar_changed_after_build":
                    with configuration.open("ab") as config:
                        config.write(b"-- changed after compilation\\n")
            '''))
        alr.chmod(0o755)
        self.source.write_bytes(CANONICAL)
        for mode in ("tool_failure", "missing_report", "unindexed_report", "flow_only", "outside_spark", "extra_entity",
                     "unproved", "nonempty_flow", "skipped_flow", "stopped", "skipped", "assumption", "warning",
                     "source_changed_during_proof", "build_failure", "source_changed_during_build",
                     "success", "run_failure", "large_report", "maximum_report", "oversized_report", "large_rejected",
                     "null_raw_report_limit"):
            with self.subTest(mode=mode):
                (sandbox / "scenario").write_text(mode)
                (sandbox / "build_invoked").unlink(missing_ok=True)
                (sandbox / "routing_checked").unlink(missing_ok=True)
                command = "run" if mode in ("success", "run_failure") else "compile"
                result = subprocess.run([str(fixture_silver), command, str(self.source)], cwd=self.directory.name,
                                        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                        env={**os.environ,
                                             "ALIRE_SETTINGS_DIR": str(sandbox / "inherited-settings"),
                                             "ALR_CONFIG": str(sandbox / "inherited-legacy-settings"),
                                             "GPR_CONFIG": "untrusted.cgpr",
                                             "GPR_PROJECT_PATH": "untrusted-projects",
                                             "GPR_PROJECT_PATH_FILE": "untrusted-list",
                                             "ADA_PROJECT_PATH": "untrusted-ada"},
                                        # Full-size reports exercise bounded scans on
                                        # potentially contended hosts.
                                        timeout=120 if mode in ("maximum_report", "oversized_report",
                                                               "large_rejected") else 30)
                successful = mode in ("success", "large_report", "maximum_report")
                expected_status = 0 if successful else 9 if mode == "run_failure" else 3
                self.assertEqual(result.returncode, expected_status, result.stdout)
                if mode == "run_failure":
                    self.assertIn("Execution returned status 9.", result.stdout)
                    self.assertNotIn("Execution failed:", result.stdout)
                self.assertTrue((sandbox / "routing_checked").is_file(), result.stdout)
                project = Path((sandbox / "routing_checked").read_text())
                self.assertTrue(project.is_relative_to(sandbox / HOST.artifacts.relative_to(ROOT)))
                published = successful or mode == "run_failure"
                self.assertEqual("Executable:" in result.stdout, published, result.stdout)
                self.assertEqual("Execution completed successfully." in result.stdout, mode == "success")
                self.assertEqual((sandbox / "build_invoked").exists(),
                                 mode in ("build_failure", "source_changed_during_build", "run_failure") or successful)
                for path in protected_settings:
                    self.assertEqual(path.read_bytes(),
                                     b"settings outside the selected host must remain unchanged")
                self.assertEqual(self.source.read_bytes(), CANONICAL)
        # Replay the accepted reports from the actual three-unit getter run.
        from tests.test_protected_reports import CASES as protected_cases, blob

        protected = protected_cases["integrated_getter"]
        author_units = Path(self.directory.name) / "protected"
        author_units.mkdir()
        for filename, digest in protected["sources"].items():
            (author_units / filename).write_bytes(blob(digest))
        (sandbox / "expected-ravenscar.adc").write_bytes(PROTECTED_CONFIGURATION)
        reports = sandbox / "protected-reports"
        for filename, digest in protected["reports"].items():
            destination = reports / filename
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(blob(digest))
        for mode, diagnostic, built in (
            ("ravenscar_intact", None, True),
            ("ravenscar_missing_after_proof",
             "Infrastructure error: package source changed during verification.", False),
            ("ravenscar_changed_after_build",
             "Infrastructure error: package source changed during compilation.", True),
        ):
            with self.subTest(mode=mode):
                (sandbox / "scenario").write_text(mode)
                (sandbox / "build_invoked").unlink(missing_ok=True)
                result = subprocess.run([str(fixture_silver), "compile", str(author_units / "main.adb")],
                                        cwd=self.directory.name, text=True, stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT, timeout=30)
                self.assertEqual(result.returncode, 0 if diagnostic is None else 3, result.stdout)
                if diagnostic is not None:
                    self.assertIn(diagnostic, result.stdout)
                self.assertEqual((sandbox / "build_invoked").exists(), built, result.stdout)
                self.assertEqual("Executable:" in result.stdout, diagnostic is None, result.stdout)
        # Checking alone never invokes the fixture tools or creates a workspace.
        before = set(fixture_host.artifacts.glob("program-*"))
        (sandbox / "routing_checked").unlink(missing_ok=True)
        checked = subprocess.run([str(fixture_silver), "check", str(self.source)],
                                 cwd=self.directory.name, capture_output=True, text=True, timeout=10)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertFalse((sandbox / "routing_checked").exists())
        self.assertEqual(set(fixture_host.artifacts.glob("program-*")), before)


if __name__ == "__main__":
    unittest.main()
