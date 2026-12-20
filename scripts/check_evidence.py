#!/usr/bin/env python3
"""Audit GNATprove 16.1 evidence for every Silver-owned compilation unit.

This development/CI check supplements the compiler's SPARK verification. It does
not implement admission, compilation, or a substitute theorem about Silver.
"""

from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Mapping
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys

if __package__:
    from .platforms import native_layout
    from .bootstrap import runtime_source_configuration
else:
    from platforms import native_layout
    from bootstrap import runtime_source_configuration

ROOT = Path(__file__).resolve().parents[1]

# These are bodyless declarations of approved existing OS/runtime entry points.
# GNATprove labels their imported functions "spec", not "all". Pin their complete declaration and
# contract tokens (comments/whitespace excluded), not just their filenames.
# Any interface change requires reviewing the external trust boundary again.
TRUSTED_IMPORT_SPECS = {
    # LP64 POSIX read(int, void *, size_t) on one writable unsigned byte.
    "silver_input_libc.ads": "e67a525898b659d33551c755e3ba56f07ef9935ad9919489bad6ea44ae992375",
    # Existing Ada.Environment_Variables.Value (Name, Default), stable environment.
    "silver_image_runtime.ads": "c0c23f506cf7729cdf3d25aa17947a3c38fd0de950121a33d34661c36147daba",
    # POSIX link: atomic publication without replacing an existing theorem file.
    "silver_image_libc.ads": "a238d42e792493f88179a0cb75bf21a55417911edc15f80726c86760fa48cd56",
    # fopen, fgetc, fputc, ferror, fclose, system, mkdir, mkdtemp
    "silver_libc.ads": "fb760228a2f4a4521fb2ea1959c52454de49717f0c5762c4e462daf1b72b7d0d",
    # ada__command_line__argument_count, ada__command_line__argument,
    # __gnat_set_exit_status (original GNAT runtime symbols)
    "silver_runtime.ads": "1f068e3ef313bdcdc7ada3b2ca7f3d1688db337d6645c9d931baec7a245df32b",
    # GNAT System.OS_Lib.Errno (C), Spawn and System.Strings.Free (Ada)
    "silver_process_runtime.ads": "1c3f2d2c90483f42ff833d108be9649fc8f8af9f09f93510009a64a45f46b928",
    # putchar, fflush and __gnat_set_exit_status (existing output/status interface)
    "silver_output_libc.ads": "ca1aaff15cdf9a2c780f92f6cace9dd49903896b37ddfb01d65833c8333fdb13",
}
TRUSTED_IMPORT_ENTITIES = {
    "silver_input_libc": {"Silver_Input_Libc.Read_Byte"},
    "silver_image_runtime": {"Silver_Image_Runtime.Environment_Value"},
    "silver_libc": {f"Silver_Libc.{name}" for name in
                    ("C_Open", "C_Get", "C_Put", "C_Error", "C_Close", "C_System", "C_Mkdir", "C_Mkdtemp")},
    "silver_runtime": {f"Silver_Runtime.{name}" for name in
                       ("Argument_Count", "Argument", "Set_Exit_Status")},
    "silver_process_runtime": {"Silver_Process_Runtime.Errno", "Silver_Process_Runtime.Spawn",
                               "Silver_Process_Runtime.Free_List"},
    "silver_output_libc": {f"Silver_Output_Libc.{name}" for name in
                           ("Put_Byte", "Flush", "Set_Exit_Status")},
    "silver_image_libc": {"Silver_Image_Libc.C_Link"},
}

# These documented proof limitations withhold information from the prover;
# they do not assume correctness, skip checks, or suppress obligations. All
# actual flow/proof checks must still be discharged. See the contracts-recursive
# and numeric-variant entries in SPARK 16.1 UG proof_limitations.rst.
PROOF_LIMITATION_NOTES = {"contracts-recursive", "numeric-variant"}
IMAGE_ADVISORY_TEXT = ('references to the "Image" attribute are handled in an imprecise way, '
                       'so nothing will be known about the evaluation of the attribute reference '
                       'apart from a bound on its length [imprecise-image]')
# The pinned producer renders the attribute using these three unit-casing forms.
IMAGE_ADVISORY_TEXTS = (IMAGE_ADVISORY_TEXT,
                        IMAGE_ADVISORY_TEXT.replace('"Image"', '"image"'),
                        IMAGE_ADVISORY_TEXT.replace('"Image"', '"IMAGE"'))
# This pinned flow limitation withholds the full-array-initialization inference;
# it neither assumes initialization nor removes a flow/proof obligation. Keep it
# separate from proof limitations and application diagnostics, and restrict it to
# the reviewed compiler bodies. See SPARK 16.1 UG flow_limitations.rst and
# Warn_Init_Array in the pinned producer's vc_kinds.ads.
ARRAY_INITIALIZATION_ADVISORY_TEXT = (
    'initialization of an array in FOR loop is handled imprecisely [array-initialization]')
ARRAY_INITIALIZATION_UNITS = {"silver_output_profile", "silver_protected_report_evidence"}
# GNATprove and the pinned GNAT compiler use the same arithmetic association.
# This portability advisory concerns other compilers, not withheld proof facts.
# Restrict even imported-spec occurrences to the reviewed compiler origins.
OPERATOR_REASSOCIATION_ADVISORY_TEXT = (
    'possible reassociation due to missing parentheses [operator-reassociation]')
OPERATOR_REASSOCIATION_SOURCES = {
    "silver_function_bindings": {"silver_function_bindings.ads"},
    "silver_procedure_bindings": {"silver_procedure_bindings.ads"},
    "silver_library_reports": {"silver_library_reports.adb"},
    "silver_protected_report_evidence": {"silver_protected_report_evidence.adb"},
    "silver_output_profile": {"silver_output_profile.adb", "silver_function_bindings.ads",
                              "silver_procedure_bindings.ads"},
}
# Runtime units need verification even when the compiler Main does not call them.
# GNATprove's default only analyzes Main and its transitive dependency closure.
PROOF_OPTIONS = ["-U", "--mode=all", "--report=all", "--warnings=error",
                 "--checks-as-errors=on", "--level=2", "--prover=cvc5,z3,altergo",
                 "--timeout=60", "--memlimit=4000"]
TRUSTED_RUNTIME_CALLEES = {
    "Interfaces.C.To_C": "i-c.ads", "Interfaces.C.To_Ada": "i-c.ads",
    "Ada.Text_IO.Put": "a-textio.ads", "Ada.Text_IO.Put_Line": "a-textio.ads",
    "Ada.Text_IO.New_Line": "a-textio.ads",
}

# GNATprove interprets SPARK.Big_Integers (an Ada runtime rename) and the
# selected functional sequence instance mathematically. These are vendor
# premises, not proved Silver bodies. Keep names and declaration origins exact;
# audit_sources enables them only after checking the actual Static ghost
# Character/Use_Logical_Equality instance. See the SPARKlib trusted boundary.
SEQUENCE_UNIT = "silver_report_projection_model"
SEQUENCE_NAME = "Silver_Report_Projection_Model.Byte_Sequences"
SEQUENCE_INSTANCES = {
    SEQUENCE_UNIT: SEQUENCE_NAME,
    "silver_image_files": "Silver_Image_Files.Bytes",
}
SIGNED_CONVERSION_UNIT = "silver_image_files"
SIGNED_CONVERSION_NAME = "Silver_Image_Files.Counts"
SEQUENCE_VENDOR = "spark-containers-functional-infinite_sequences.ads"
SEQUENCE_DECLARATIONS = {
    "Sequence": ((74, 9),), "Length": ((103, 13),), "Get": ((110, 13),),
    "Last": ((119, 13),), "Logical_Eq": ((139, 13),), '"="': ((146, 13),),
    "Lemma_Eq_Extensional": ((157, 14),), '"<"': ((166, 13),),
    '"<="': ((178, 13),), "Equivalent_Sequences": ((194, 13),),
    "Contains": ((209, 13),), "Find": ((227, 13),),
    "Empty_Sequence": ((245, 13),), "Set": ((255, 13),),
    "Add": ((269, 13), (282, 13)), "Remove": ((311, 13),),
    "Iter_First": ((383, 13),), "Iter_Has_Element": ((386, 13),),
    "Iter_Next": ((396, 13),), "Element_Logic_Equal": ((411, 13),),
    "Constant_Range": ((417, 13),), "Equal_Prefix": ((436, 13),),
    "Equal_Except": ((450, 13), (467, 13)), "Range_Equal": ((484, 13),),
    "Range_Shifted": ((500, 13),), "Aggr_Append": ((534, 14),),
}
BIG_INTEGER_DECLARATIONS = {
    '"="': (39,), '"<"': (41,), '"<="': (43,), '">"': (45,),
    '">="': (47,), "To_Big_Integer": (49,), "To_Integer": (70,),
    "From_String": (118,), '"+"': (135,), '"-"': (129, 138),
}
BIG_INTEGER_VALIDITY_TEXT = "function Is_Valid is assumed to return True"
BIG_INTEGER_VALIDITY_LOCATIONS = {(36, 32), (54, 17), (60, 17)}


def entity_origin(entity: dict) -> tuple:
    return tuple((item.get("file"), item.get("line"), item.get("column"))
                 for item in entity.get("sloc", []))


def sequence_entities(instance: tuple[int, int, int], *, unit: str = SEQUENCE_UNIT) -> set[tuple]:
    name_prefix = SEQUENCE_INSTANCES[unit]
    line, package_column, name_column = instance
    location = (unit + ".ads", line, package_column)
    entries = {(name_prefix, ((unit + ".ads", line, name_column),))}
    for name, positions in SEQUENCE_DECLARATIONS.items():
        for vendor_line, column in positions:
            entries.add((name_prefix + "." + name,
                         ((SEQUENCE_VENDOR, vendor_line, column), location)))
    entries.add((name_prefix + ".Eq_Checks.Logical_Eq",
                 (("spark-containers-parameter_checks.ads", 54, 16),
                  (SEQUENCE_VENDOR, 354, 4), location)))
    return entries


def signed_conversion_entities(instance: tuple[int, int, int]) -> set[tuple]:
    """The two vendor specs of the reviewed byte-count conversion instance."""
    line, package_column, _ = instance
    location = (SIGNED_CONVERSION_UNIT + ".ads", line, package_column)
    return {(SIGNED_CONVERSION_NAME + "." + name,
             (("a-nbnbin.ads", vendor_line, 16), location))
            for name, vendor_line in (("To_Big_Integer", 82), ("From_Big_Integer", 85))}


def big_integer_callee(entity: dict) -> bool:
    return any(entity.get("name") == "Ada.Numerics.Big_Numbers.Big_Integers." + name
               and entity_origin(entity) == (("a-nbnbin.ads", line, 13),)
               for name, lines in BIG_INTEGER_DECLARATIONS.items() for line in lines)


def big_integer_validity(rule: str, file: str, line: int, column: int,
                         message: dict) -> bool:
    return (rule == "error" and file == "a-nbnbin.ads"
            and (line, column) in BIG_INTEGER_VALIDITY_LOCATIONS
            and message == {"text": BIG_INTEGER_VALIDITY_TEXT})


class EvidenceError(ValueError):
    """The supplied reports do not establish complete successful analysis."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise EvidenceError(message)


def unique_json_object(pairs: list[tuple]) -> dict:
    result = dict(pairs)
    require(len(result) == len(pairs), "static tasks: duplicate JSON object member")
    return result


def read_json(path: Path, *, unique: bool = False) -> dict:
    require(path.is_file(), f"missing report: {path}")
    try:
        value = json.loads(path.read_text(), object_pairs_hook=unique_json_object if unique else None)
    except (OSError, UnicodeError, json.JSONDecodeError, RecursionError) as error:
        raise EvidenceError(f"cannot read report: {path}") from error
    require(isinstance(value, dict), f"not a report object: {path}")
    return value


def source_tokens(source: Path) -> list[str]:
    """Tokenize the deliberately ASCII compiler-source policy subset.

    Reject all unsupported bytes even in comments. In particular VT/FF end Ada
    comments, and a qualified expression's apostrophe is not a character literal.
    This gate supplements GNAT's parser; it does not parse Silver programs.
    """
    data = source.read_bytes()
    require(all(byte in (9, 10, 13) or 32 <= byte <= 126 for byte in data),
            f"{source}: unsupported compiler-source byte")
    text = data.decode("ascii")
    tokens: list[str] = []
    index = 0
    literal_predecessors = {"return", "then", "else", "is", "when", "and", "or", "not", "in"}
    while index < len(text):
        char = text[index]
        if char.isspace():
            index += 1
        elif text.startswith("--", index):
            while index < len(text) and text[index] not in "\r\n":
                index += 1
        elif char == '"':
            start = index
            index += 1
            while index < len(text):
                require(text[index] not in "\r\n", f"{source}: newline in string literal")
                if text[index] == '"':
                    index += 1
                    if index < len(text) and text[index] == '"':
                        index += 1
                        continue
                    break
                index += 1
            else:
                raise EvidenceError(f"{source}: unterminated string literal")
            tokens.append(text[start:index])
        elif char == "'" and index + 2 < len(text) and text[index + 2] == "'" and not (
                tokens and (tokens[-1] in (")", "]") or
                            (tokens[-1][0].isalpha() and tokens[-1].lower() not in literal_predecessors))):
            tokens.append(text[index:index + 3])
            index += 3
        elif char.isalpha():
            start = index
            while index < len(text) and (text[index].isalnum() or text[index] == "_"):
                index += 1
            tokens.append(text[start:index])
        else:
            require(char != "%", f"{source}: alternate percent-delimited strings are outside the compiler policy")
            tokens.append(char)
            index += 1
    return tokens


def audit_sequence_instance(source: Path) -> tuple[int, int, int]:
    tokens = "".join(source_tokens(source)).lower()
    require(source.stem in SEQUENCE_INSTANCES, f"{source}: unreviewed proof-container unit")
    if source.stem == SEQUENCE_UNIT:
        declaration = (
            "packagesilver_report_projection_modelwithspark_mode=>on,ghost=>staticis"
            "usespark.big_integers;usesilver_report_projection_types;"
            "packagebyte_sequencesisnewspark.containers.functional.infinite_sequences"
            "(element_type=>character,use_logical_equality=>true);")
    else:
        # This executable unit has static ghost observations; the instance's
        # element/equality policy and every observation declaration stay exact.
        declaration = (
            "packagesilver_image_fileswithspark_mode=>onis"
            "packagemodelrenamessilver_image_model;usetypemodel.plan;"
            "usetypemodel.plan_kind;usetypemodel.byte_count;"
            "packagebytesisnewspark.containers.functional.infinite_sequences"
            "(element_type=>character,use_logical_equality=>true);usetypebytes.sequence;")
        for observation in ("read_bytes", "copied_bytes", "written_bytes"):
            require(tokens.count(observation + ":bytes.sequence:=bytes.empty_sequencewithghost=>static;") == 1,
                    f"{source}: unreviewed proof-container ghost observation")
    require(tokens.count(declaration) == 1,
            f"{source}: unreviewed proof-container instance or ghost context")
    text = source.read_text()
    name = SEQUENCE_INSTANCES[source.stem].split(".")[-1]
    declarations = list(re.finditer(
        r"(?mi)^[ \t]*(package)[ \t]+(" + re.escape(name) + r")\s+is\s+new\b", text))
    require(len(declarations) == 1, f"{source}: ambiguous proof-container instance location")
    match = declarations[0]
    start = text.rfind("\n", 0, match.start(1)) + 1
    return (text.count("\n", 0, match.start(1)) + 1,
            match.start(1) - start + 1, match.start(2) - start + 1)


def audit_signed_conversion_instance(source: Path) -> tuple[int, int, int]:
    # The complete declaration prefix fixes both visible generic resolution and
    # its actual signed type. No earlier declaration can shadow either name.
    tokens = "".join(source_tokens(source)).lower()
    declaration = (
        "withada.text_io;withspark.big_integers;"
        "withspark.containers.functional.infinite_sequences;"
        "withsilver_image_model;withsilver_platform;"
        "packagesilver_image_fileswithspark_mode=>onis"
        "packagemodelrenamessilver_image_model;usetypemodel.plan;"
        "usetypemodel.plan_kind;usetypemodel.byte_count;"
        "packagebytesisnewspark.containers.functional.infinite_sequences"
        "(element_type=>character,use_logical_equality=>true);usetypebytes.sequence;"
        "usespark.big_integers;packagecountsisnewsigned_conversions(model.byte_count);")
    require(source.stem == SIGNED_CONVERSION_UNIT and tokens.startswith(declaration)
            and tokens.count("packagecountsisnew") == 1,
            f"{source}: unreviewed signed-conversion instance or context")
    text = source.read_text()
    declarations = list(re.finditer(
        r"(?mi)^[ \t]*(package)[ \t]+(Counts)\s+is\s+new\b", text))
    require(len(declarations) == 1, f"{source}: ambiguous signed-conversion instance location")
    match = declarations[0]
    start = text.rfind("\n", 0, match.start(1)) + 1
    return (text.count("\n", 0, match.start(1)) + 1,
            match.start(1) - start + 1, match.start(2) - start + 1)


def coverage_summaries(summary: str) -> dict[str, tuple[int, int]]:
    rows = re.findall(r"in unit ([^,\s]+), (\d+) subprograms and packages out of (\d+) analyzed", summary)
    return {name: (int(analyzed), int(total)) for name, analyzed, total in rows}


def audit_unit_coverage(unit: str, entities: dict, coverage: dict, summary: tuple[int, int],
                        import_names: set[str], vendor_specs: set[tuple]) -> tuple[set[str], int, int]:
    """Check every owned entity, including approved source-bound spec-only declarations."""
    require(coverage.keys() <= entities.keys(), f"{unit}: coverage names an unknown entity")
    imports = vendor = 0
    for key, value in coverage.items():
        entity = entities[key]
        trusted_import = value == "spec" and entity.get("name") in import_names
        trusted_vendor = value == "spec" and (entity.get("name"), entity_origin(entity)) in vendor_specs
        require(value == "all" or trusted_import or trusted_vendor,
                f"{unit}: entity outside full SPARK: {entity.get('name')} at {entity_origin(entity)}")
        imports += int(trusted_import)
        vendor += int(trusted_vendor)
    # Entities may also name callees in trusted runtime units. Coverage is
    # required for the entities declared by this unit, not those imports.
    owned = {key for key, entity in entities.items()
             if any(Path(loc["file"]).stem == unit for loc in entity.get("sloc", []))}
    require(bool(owned), f"{unit}: no owned entities in report")
    require(owned <= coverage.keys(), f"{unit}: missing owned entity coverage")
    require(summary == (sum(coverage[key] == "all" for key in owned), len(owned)),
            f"{unit}: summary/entity coverage mismatch")
    if vendor_specs:
        require(vendor_specs <= {(entities[key].get("name"), entity_origin(entities[key])) for key in owned},
                f"{unit}: missing reviewed vendor declaration coverage")
    if import_names:
        require(import_names <= {entities[key]["name"] for key in owned},
                f"{unit}: missing approved import declaration coverage")
    return owned, imports, vendor


def application_inventory(prefix: str, functions: tuple[str, ...],
                          procedures: Mapping[str, tuple[str, ...]] | None,
                          formals: Mapping[str, tuple[tuple[str, str], ...]] | None,
                          *, complete_formals: bool = False) -> dict:
    """Validate caller-supplied source declarations, independently of reports."""
    identifier = r"[A-Za-z]([A-Za-z0-9]|_[A-Za-z0-9])*"
    require(isinstance(functions, tuple) and len(functions) <= 4096 // 32
            and all(isinstance(name, str) and len(name) <= 4096
                    and re.fullmatch(identifier, name) is not None for name in functions),
            "application: invalid source function inventory")
    function_names = {prefix + "." + name.lower() for name in functions}
    require(len(function_names) == len(functions), "application: duplicate source function name")
    procedures = {} if procedures is None else procedures
    require(isinstance(procedures, Mapping) and len(procedures) <= 4096 // 29
            and all(isinstance(name, str) and len(name) <= 4096
                    and re.fullmatch(identifier, name) is not None
                    and isinstance(outputs, tuple)
                    and all(isinstance(output, str) and len(output) <= 4096
                            and re.fullmatch(identifier, output) is not None for output in outputs)
                    and len({output.lower() for output in outputs}) == len(outputs)
                    for name, outputs in procedures.items())
            and sum(len(outputs) for outputs in procedures.values()) <= 4096 // 7,
            "application: invalid source procedure inventory")
    procedure_outputs = {prefix + "." + name.lower(): outputs for name, outputs in procedures.items()}
    procedure_names = set(procedure_outputs)
    require(len(procedure_names) == len(procedures) and not (function_names & procedure_names),
            "application: duplicate source subprogram name")
    callable_names = function_names | procedure_names
    formals = {} if formals is None else formals
    require(isinstance(formals, Mapping)
            and all(isinstance(owner, str) and prefix + "." + owner.lower() in callable_names
                    and isinstance(items, tuple)
                    and all(isinstance(item, tuple) and len(item) == 2
                            and isinstance(item[0], str) and len(item[0]) <= 4096
                            and re.fullmatch(identifier, item[0]) is not None
                            and item[1] in ("in", "out", "in out") for item in items)
                    and len({item[0].lower() for item in items}) == len(items)
                    for owner, items in formals.items())
            and sum(len(items) for items in formals.values()) <= 4096 // 7,
            "application: invalid source formal inventory")
    source_formals = {prefix + "." + owner.lower(): items for owner, items in formals.items()}
    require(len(source_formals) == len(formals)
            and (not complete_formals or source_formals.keys() == callable_names)
            and all(all(mode == "in" for _, mode in items) if owner in function_names
                    else {name for name, mode in items if mode == "out"} == set(procedure_outputs[owner])
                    for owner, items in source_formals.items()),
            "application: inconsistent source formal inventory")
    spelling = {prefix + "." + name.lower(): name for name in (*functions, *procedures)}
    return dict(function_names=function_names, procedures=procedures,
                procedure_outputs=procedure_outputs, procedure_names=procedure_names,
                callable_names=callable_names, source_formals=source_formals, spelling=spelling)


def protected_inventory(package_name: str, package_inventory: dict, main_inventory: dict,
                        specification: Mapping) -> dict:
    """Combine source declarations while retaining the object's distinct Ada scope."""
    identifier = r"[A-Za-z](?:[A-Za-z0-9]|_[A-Za-z0-9])*"
    require(isinstance(specification, Mapping), "application: invalid protected object inventory")
    name = specification.get("name")
    require(isinstance(name, str) and len(name) <= 4096 and re.fullmatch(identifier, name),
            "application: invalid protected object name")
    root = package_name + "." + name
    prefix = root.lower()
    operations = application_inventory(prefix, specification.get("functions"),
                                      specification.get("procedures"), specification.get("formals"),
                                      complete_formals=True)
    ordinary = package_inventory["callable_names"]
    states = specification.get("states")
    require(prefix not in ordinary and operations["callable_names"]
            and isinstance(states, tuple) and len(states) <= 4096 // 7
            and all(isinstance(s, str) and len(s) <= 4096 and re.fullmatch(identifier, s) for s in states)
            and len(set(s.lower() for s in states)) == len(states)
            and not {prefix + "." + s.lower() for s in states} & operations["callable_names"],
            "application: inconsistent protected declarations")
    sites = specification.get("declarations")
    expected_sites = ({"main", package_name.lower(), prefix} | ordinary | operations["callable_names"]
                      | main_inventory["callable_names"])
    def source_point(point):
        return (isinstance(point, tuple) and len(point) == 2
                and all(type(value) is int and value > 0 for value in point))
    require(isinstance(sites, Mapping) and all(isinstance(n, str) and source_point(v)
            for n, v in sites.items()) and {n.lower() for n in sites} == expected_sites
            and len(sites) == len(expected_sites),
            "application: missing or invalid protected source declarations")
    declarations = {n.lower(): v for n, v in sites.items()}
    spec_after = specification.get("specification_after")
    require(source_point(spec_after) and declarations[prefix] < spec_after
            and all(declarations[prefix] < declarations[op] < spec_after for op in operations["callable_names"])
            and all(declarations[op] >= spec_after for op in ordinary),
            "application: invalid protected specification span")
    bodies = specification.get("bodies")
    require(isinstance(bodies, Mapping) and all(isinstance(n, str) and isinstance(bounds, tuple)
            and len(bounds) == 2 and all(source_point(point) for point in bounds)
            and bounds[0] < bounds[1] for n, bounds in bodies.items())
            and {n.lower() for n in bodies} == operations["callable_names"]
            and len(bodies) == len(operations["callable_names"]), "application: invalid protected body spans")
    initializers = specification.get("integer_initializer_sites")
    require(isinstance(initializers, tuple) and len(initializers) <= 4096
            and all(source_point(x) and declarations[prefix] < x < spec_after for x in initializers),
            "application: invalid protected integer initialization sites")
    for field in ("function_names", "procedure_names", "procedure_outputs", "source_formals",
                  "callable_names", "spelling"):
        package_inventory[field] = package_inventory[field] | operations[field]
    outputs = specification.get("output_sites")
    expected_outputs = {owner + "." + formal.lower()
                        for inventory in (package_inventory, main_inventory)
                        for owner, names in inventory["procedure_outputs"].items() for formal in names}
    require(isinstance(outputs, Mapping) and len(outputs) == len(expected_outputs)
            and all(isinstance(n, str) and source_point(v) for n, v in outputs.items())
            and {n.lower() for n in outputs} == expected_outputs,
            "application: missing or invalid output formal source locations")
    calls = specification.get("calls")
    require(isinstance(calls, Mapping) and all(isinstance(n, str) and isinstance(edges, tuple)
            and all(isinstance(e, str) and e.lower() in package_inventory["callable_names"] for e in edges)
            and len(set(e.lower() for e in edges)) == len(edges) for n, edges in calls.items())
            and {n.lower() for n in calls} == ordinary | {"main"} and len(calls) == len(ordinary) + 1,
            "application: invalid original package call graph")
    return dict(name=root, prefix=prefix, operations=operations, ordinary=ordinary,
                bodies={n.lower(): bounds for n, bounds in bodies.items()},
                calls={n.lower(): {e.lower() for e in es} for n, es in calls.items()},
                declarations=declarations, states=states, specification_after=spec_after,
                output_sites={n.lower(): v for n, v in outputs.items()},
                integer_initializer_sites=set(initializers))


def task_work_order_json(text: str):
    """Decode deeply nested Why terms without depending on Python's call stack.

    A legal eager Boolean chain can put more than a thousand arrays inside
    one work order. Keep the standard decoder for scalar tokens, including
    string escapes, and track open containers explicitly.
    """
    decoder = json.JSONDecoder()
    space = re.compile(r"[ \t\r\n]*")

    def skip(pos):
        return space.match(text, pos).end()

    def malformed(pos):
        return json.JSONDecodeError("Malformed task work order", text, pos)

    stack = []
    pos = skip(0)
    while True:
        token = text[pos:pos + 1]
        if token in ("[", "{"):
            container = [] if token == "[" else {}
            pos = skip(pos + 1)
            closing = "]" if token == "[" else "}"
            if text[pos:pos + 1] != closing:
                stack.append(container)
                continue
            value = container
            pos += 1
        else:
            value, pos = decoder.raw_decode(text, pos)

        while True:
            pos = skip(pos)
            if not stack:
                if pos != len(text):
                    raise malformed(pos)
                return value
            parent = stack[-1]
            if isinstance(parent, dict):
                if not isinstance(value, str) or text[pos:pos + 1] != ":":
                    raise malformed(pos)
                require(value not in parent, "static tasks: duplicate JSON object member")
                stack.append(value)
                pos = skip(pos + 1)
                break
            if isinstance(parent, str):
                stack.pop()
                stack[-1][parent] = value
                closing = "}"
            else:
                parent.append(value)
                closing = "]"
            if text[pos:pos + 1] == ",":
                pos = skip(pos + 1)
                break
            if text[pos:pos + 1] != closing:
                raise malformed(pos)
            pos += 1
            value = stack.pop()


def read_main_work_order(path: Path, *, task: bool = False) -> dict | None:
    """Read a present work order and distinguish it from a genuinely absent one."""
    subject = "static task" if task else "Main"
    try:
        path.lstat()
    except FileNotFoundError:
        return None
    except OSError as error:
        raise EvidenceError(f"application: cannot inspect {subject} proof work order: {path}") from error

    try:
        with open(path, encoding="utf-8", opener=lambda name, flags: os.open(name, flags | os.O_NONBLOCK)) as stream:
            require(stat.S_ISREG(os.fstat(stream.fileno()).st_mode),
                    f"application: {subject} proof work order is not a regular file: {path}")
            tree = task_work_order_json(stream.read()) if task else json.load(stream)
    except (OSError, UnicodeError, json.JSONDecodeError, RecursionError) as error:
        raise EvidenceError(f"application: cannot read {subject} proof work order: {path}") from error
    require(isinstance(tree, dict) and isinstance(tree.get("theory_declarations"), list),
            f"application: malformed {subject} proof work order")
    return tree


def protected_call_evidence(report_dir: Path, package: str, package_stem: str, protected: dict,
                            main_inventory: dict, main_runtime: dict, package_runtime: dict) -> tuple[bool, str]:
    """Recover the per-target locking closure and producer version from the two units."""
    root = protected["prefix"].replace(".", "__")
    op_names = protected["operations"]["callable_names"]
    calls = protected["calls"]
    def symbol(name):
        if name in op_names:
            return root + "T__" + name.rsplit(".", 1)[1]
        return name.replace(".", "__")
    package_names = {package} | protected["ordinary"] | op_names
    main_names = {"main"} | main_inventory["callable_names"]
    symbols = {symbol(n): n for n in package_names | main_names}
    runtime_calls = {"main": main_runtime["owner"]}
    for prefix, runtime in (("main", main_runtime), (package, package_runtime)):
        for procedure, direct in runtime["direct"].items():
            runtime_calls[prefix + "." + procedure.lower()] = direct
    runtime_symbols = {symbol(name.lower()): op for op, name in APPLICATION_OPERATIONS.items()}
    reachable_edges = {}
    locking = set()
    package_spec_hashes = []
    versions = set()
    for unit, stem, names in (("main", "main", main_names), (package, package_stem, package_names)):
        filename = stem + "~1.ali"
        before, after = report_dir / "phase1" / filename, report_dir / filename
        require(before.is_file() and after.is_file(), "application: missing protected call evidence")
        contents = before.read_bytes()
        require(after.read_bytes() == contents, "application: inconsistent protected call evidence")
        require(b"\0" not in contents, "application: NUL in protected ALI")
        # Match Read_Unit's byte separators before decoding. An absolute D
        # dependency (possibly quoted and containing spaces) cannot select
        # the package spec. Preserve its opaque path bytes one for one.
        lines = []
        for line in contents.split(b"\n"):
            fields = re.findall(rb"[^ \t\r]+", line)
            if not fields:
                continue
            absolute = len(fields) >= 2 and fields[0] == b"D" and fields[1].startswith((b"/", b'"/'))
            require(line.isascii() or absolute, "application: non-ASCII byte in protected ALI")
            lines.append([field.decode("latin-1") for field in fields])
        headers = [row for row in lines if row[0] == "QQ"]
        require(len(headers) == 1 and len(headers[0]) == 4
                and headers[0][:3] == ["QQ", "SPARKVERSION", "FSF"]
                and len(headers[0][3]) <= 4096 + 16
                and re.fullmatch(r"16\.1\.(?:0|[1-9][0-9]*)", headers[0][3]),
                "application: invalid protected ALI version")
        header, = headers
        versions.add(header[3])
        require(lines[-1] == ["GG", "EK_END_MARKER"]
                and lines.count(lines[-1]) == 1, "application: incomplete protected call section")
        originals = [(s[1], s[2]) for s in lines if s[0] == "U" and len(s) >= 3]
        expected = [(unit + "%b", stem + ".adb")]
        if unit == package:
            expected.append((unit + "%s", stem + ".ads"))
        require(originals == expected, "application: wrong protected call evidence unit")
        spec = [s[3] for s in lines if len(s) == 5 and s[:2] == ["D", package_stem + ".ads"]
                and s[4] == package + "%s" and re.fullmatch("[0-9a-fA-F]{8}", s[3])]
        require(len(spec) == 1, "application: missing protected package dependency")
        package_spec_hashes.extend(spec)
        instance = 0
        unit_locks = False
        seen = set()
        for row in lines[lines.index(header) + 1:]:
            require(len(row) >= 2 and row[0] == "GG", "application: malformed protected call section")
            if row[1] == "EK_DIRECT_CALLS":
                require(len(row) >= 4 and row[2] in symbols and symbols[row[2]] in names
                        and row[2] not in seen and row[3].isascii() and row[3].isdigit()
                        and str(len(row[4:])) == row[3] and len(set(row[4:])) == len(row[4:]),
                        "application: malformed protected call owner or edge count")
                owner = symbols[row[2]]
                seen.add(row[2])
                require((owner not in op_names and owner != package) or not row[4:],
                        "application: protected action and package elaboration must be call-free")
                edges = set()
                for target in row[4:]:
                    if target in symbols:
                        callee = symbols[target]
                        local = (unit == "main" and callee in main_inventory["callable_names"]
                                 and (owner == "main" or
                                      (protected["declarations"][callee] < protected["declarations"][owner]
                                       and (owner in main_inventory["procedure_names"]
                                            or callee in main_inventory["function_names"]))))
                        require(local
                                or callee in calls.get(owner, ()),
                                "application: retained call outside original source")
                        edges.add(callee)
                    else:
                        require(target in runtime_symbols
                                and runtime_symbols[target] in runtime_calls.get(owner, ()),
                                "application: unknown or unowned runtime call")
                reachable_edges[owner] = edges
            elif row[1] == "EK_LOCKING_CALL":
                require(len(row) == 5 and row[2] in seen and row[3] == root
                        and row[4] in symbols and symbols[row[4]] in op_names
                        and symbols[row[4]] in calls.get(symbols[row[2]], ())
                        and symbols[row[2]] not in locking, "application: invalid protected locking call")
                locking.add(symbols[row[2]])
                unit_locks = True
            elif row[1] == "EK_PROTECTED_INSTANCE":
                require(row[2:] == [root, "DEFAULT_PRIO"], "application: invalid protected ceiling configuration")
                instance += 1
        require(seen == {symbol(n) for n in names} and instance == int(unit_locks),
                "application: missing or duplicate protected declaration evidence")
    require(len(set(package_spec_hashes)) == 1, "application: inconsistent protected package declaration dependency")
    require(len(versions) == 1, "application: inconsistent protected ALI versions")
    require(all(not (edges & op_names) or owner in locking for owner, edges in reachable_edges.items()),
            "application: missing protected locking call")
    pending = ["main"]
    reached = set()
    while pending:
        name = pending.pop()
        if name not in reached:
            reached.add(name)
            pending.extend(reachable_edges[name] - reached)
    required = not locking.isdisjoint(reached)
    # This work order is the input to gnatwhy3. An external call in an
    # eliminated branch can lack every Main .spark dependency while retaining
    # both a phase-one locking row and the Main work order's check annotation.
    tree = read_main_work_order(report_dir / "main.gnat-json")
    sites = []
    if tree is not None:
        def tagged(node, tag, length):
            return isinstance(node, list) and len(node) >= length and node[0] == tag

        # GNAT places the contract/absence-of-run-time-errors proof in the
        # body of def inside the Main__subprogram_def theory. Declarations,
        # includes, other subprograms, labels and user literals can contain
        # the same words without issuing a Main assertion.
        for theory in tree["theory_declarations"]:
            if not (tagged(theory, "W_THEORY_DECLARATION", 5) and isinstance(theory[4], str)
                    and theory[4].lower() == "main__subprogram_def" and isinstance(theory[3], list)):
                continue
            for decl in theory[3]:
                if not (tagged(decl, "W_FUNCTION_DECL", 10) and tagged(decl[3], "W_IDENTIFIER", 4)
                        and tagged(decl[3][3], "W_NAME", 4) and decl[3][3][3] == "def"):
                    continue
                terms = [decl[9]]
                while terms:
                    term = terms.pop()
                    if not isinstance(term, list):
                        continue
                    if (tagged(term, "W_ASSERT", 4) and tagged(term[3], "W_LOC_LABEL", 5)
                            and tagged(term[3][4], "W_LABEL", 4)):
                        location, labels = term[3][3], term[3][4][3]
                        if isinstance(labels, list) and "vc:annotation" in labels:
                            for label in labels:
                                if isinstance(label, str) and re.match(r"GP_Check:\d+:VC_CEILING_PRIORITY_PROTOCOL:", label):
                                    m = re.fullmatch(r"GP_Check:\d+:VC_CEILING_PRIORITY_PROTOCOL:main\.adb:([1-9]\d*):([1-9]\d*)", label)
                                    require(m is not None and location == ["main.adb", int(m[1])],
                                            "application: malformed Main protected ceiling work order")
                                    sites.append((int(m[1]), int(m[2])))
                    terms.extend(x for x in term if isinstance(x, list))
    require(sites == ([protected["declarations"]["main"]] if required else []),
            "application: protected ceiling work order and call closure disagree")
    return required, versions.pop()


OUTPUT_OPERATIONS = {"Put": "Silver_IO.Put", "Put_Line": "Silver_IO.Put_Line"}
ARGUMENT_OPERATIONS = {name: "Silver_Arguments." + name for name in
                       ("First_Or_Default", "Input_Is_Valid", "Reject")}
APPLICATION_OPERATIONS = OUTPUT_OPERATIONS | ARGUMENT_OPERATIONS
CONTRACTED_RUNTIME_OPERATIONS = {*OUTPUT_OPERATIONS.values(), ARGUMENT_OPERATIONS["First_Or_Default"]}
OUTPUT_GLOBALS = ("Written_Bytes", "Written_Count", "Flushed", "Succeeded")
SELECTED_RUNTIME_PACKAGES = {
    "silver_io": "Silver_IO", "silver_arguments": "Silver_Arguments",
    "silver_output_libc": "Silver_Output_Libc", "silver_runtime": "Silver_Runtime",
}
SELECTED_RUNTIME_FILES = {p + ".ads" for p in SELECTED_RUNTIME_PACKAGES} | {
    "silver_io.adb", "silver_arguments.adb"}


# Only an explicit child-unit Main selects these two additional reports.
# In particular, a user package named Silver_Input_Libc can still be ordinary.
INPUT_PACKAGES = {"silver_io-input": "Silver_IO.Input", "silver_input_libc": "Silver_Input_Libc"}
INPUT_FILES = {"silver_io-input.ads", "silver_io-input.adb", "silver_input_libc.ads"}
READ_LINE = "Silver_IO.Input.Read_Line"
READ_BYTE = "Silver_Input_Libc.Read_Byte"
INPUT_CALLS = {"ada___silver_io__input__read_line": READ_LINE, "silver_io__put_line": "Silver_IO.Put_Line"}


def reader_checks() -> Counter:
    """Reviewed obligations for the selected, byte-bound reader, independent of producer IDs."""
    spec, body = "silver_io-input.ads", "silver_io-input.adb"
    checks = [
        ("GLOBAL_WRONG", spec, 24, 11, "data dependencies proved"),
        ("VC_PRECONDITION", body, 36, 34, "precondition proved"),
        ("VC_POSTCONDITION", spec, 28, 13, "postcondition proved"),
    ]
    for name, line, col in (("Line", 23, 25), ("N", 23, 49), ("Status", 23, 52),
                            ("Stop", 25, 33), ("Bytes", 25, 39), ("Used", 25, 46), ("Got", 11, 7)):
        checks.append(("UNINITIALIZED", body if name == "Got" else spec, line, col,
                       f'initialization of "{name}" proved'))
    for line, col in ((27, 43), (29, 12), (31, 12), (34, 12)):
        checks.append(("VC_LOOP_INVARIANT_INIT", body, line, col, "loop invariant initialization proved"))
        checks.append(("VC_LOOP_INVARIANT_PRESERV", body, line, col, "loop invariant preservation proved"))
    for file, line, col in ((body, 29, 46), (body, 32, 36), (body, 67, 19), (spec, 35, 56), (spec, 48, 47)):
        checks.append(("VC_INDEX_CHECK", file, line, col, "index check proved"))
    for col in (24, 40):
        checks.append(("VC_RANGE_CHECK", spec, 34, col, "range check proved"))
    return Counter(checks)


def input_claims(report: dict, expected: dict[tuple[str, str], set[tuple[str, str]]]) -> None:
    """Require the entire claim graph, including empty roots and retained call dependencies."""
    names = {}
    for key, entity in report["entities"].items():
        require(re.fullmatch(r" ?[1-9][0-9]{0,8}", key) and int(key) not in names,
                "input: invalid or duplicate entity identifier")
        names[int(key)] = entity["name"]

    def resolve(ref):
        require(isinstance(ref, dict) and ref.keys() == {"arg", "predicate"}
                and type(ref["arg"]) is int and ref["arg"] in names and isinstance(ref["predicate"], str),
                "input: malformed assumption reference")
        return names[ref["arg"]], ref["predicate"]

    claims = report.get("assumptions")
    require(isinstance(claims, list) and len(claims) == len(expected), "input: incomplete claim inventory")
    seen = set()
    for entry in claims:
        require(isinstance(entry, dict) and entry.keys() == {"claim", "assumptions"}
                and isinstance(entry["assumptions"], list), "input: malformed assumption list")
        claim = resolve(entry["claim"])
        require(claim in expected and claim not in seen
                and Counter(map(resolve, entry["assumptions"])) == Counter(expected[claim]),
                "input: unexpected owner or dependencies")
        seen.add(claim)


def input_diagnostic(check: dict, proof: bool) -> tuple:
    site = (check.get("file"), check.get("line"), check.get("col"))
    require(type(site[1]) is int and type(site[2]) is int
            and check.get("unproved_status") == {"status": "unknown"}
            and isinstance(check.get("message"), dict) and check["message"].keys() == {"text"}
            and isinstance(check["message"]["text"], str)
            and check.get("how_proved") == ("prover" if proof else "flow")
            and (not proof or (type(check.get("check_line")) is int and type(check.get("check_col")) is int
                               and (check.get("check_file"), check["check_line"], check["check_col"]) == site)),
            "input: invalid diagnostic point or proof classification")
    return check.get("rule"), *site, check["message"]["text"]


def audit_input_runtime(unit: str, report: dict, names: dict) -> list[tuple[tuple, str]]:
    spec = "silver_io-input.ads"
    sites = {READ_BYTE: ("silver_input_libc.ads", 8, 13)}
    if unit == "silver_input_libc":
        sites["Silver_Input_Libc"] = ("silver_input_libc.ads", 6, 9)
        input_claims(report, {})
        require(report.get("flow") == [] and report.get("proof") == [], "input: checks on imported body")
    else:
        sites.update({"Silver_IO.Input": (spec, 3, 19), READ_LINE: (spec, 23, 14),
                      "Silver_Output_Libc.Set_Exit_Status": ("silver_output_libc.ads", 22, 14)})
        imports = {(target, predicate) for target in (READ_BYTE, "Silver_Output_Libc.Set_Exit_Status")
                   for predicate in ("CLAIM_EFFECTS", "CLAIM_AORTE")}
        input_claims(report, {("Silver_IO.Input", "CLAIM_AORTE"): set(),
                              (READ_LINE, "CLAIM_AORTE"): imports, (READ_LINE, "CLAIM_POST"): imports})
    for key, name in names.items():
        file, line, column = sites[name]
        require(report["entities"][key]["sloc"] == [dict(file=file, line=line, column=column)],
                "input: misplaced reader declaration")
    if unit == "silver_input_libc":
        return []
    witnesses = []
    for section in ("flow", "proof"):
        for check in report[section]:
            owner = names.get(f" {check['entity']}", names.get(str(check["entity"])))
            item = input_diagnostic(check, section == "proof")
            require(owner == READ_LINE and item[0].startswith("VC_") == (section == "proof"),
                    "input: incorrect reader obligation owner or section")
            witnesses.append((item, owner))
    require(Counter(item for item, _ in witnesses) == reader_checks(), "input: reader obligations disagree")
    return witnesses


def input_inventory(source: Path, report_dir: Path) -> dict:
    """Read an admitted Main snapshot and check its original calls against both ALI phases."""
    require(source.name == "main.adb" and 0 < source.stat().st_size <= 4096,
            "input: expected original bounded Main")
    for file in SELECTED_RUNTIME_FILES | INPUT_FILES:
        snapshot = source.parent / file
        require(snapshot.is_file() and snapshot.read_bytes() == (ROOT / "src" / file).read_bytes(),
                f"input: runtime snapshot changed: {file}")
    # Token positions are GNAT's one-based, tab-expanded columns. Comments
    # and doubled-quote literals cannot introduce calls or declarations.
    tokens, sites = [], []
    # GNAT counts CR LF as one break and LF CR as two on the admitted alphabet.
    for line, text in enumerate(source.read_bytes().decode("ascii").splitlines(), 1):
        for match in re.finditer(r'--.*|"(?:[^"]|"")*"|[a-zA-Z][a-zA-Z_0-9]*|\S', text.expandtabs(8)):
            if match[0].startswith("--"):
                break
            tokens.append(match[0])
            sites.append((line, match.start() + 1))
    words = [s.lower() for s in tokens]
    require(words[:8] == ["with", "silver_io", ".", "input", ";", "procedure", "main", "is"],
            "input: unexpected Main context")
    calls = {READ_LINE: [], "Silver_IO.Put_Line": []}
    declared, buffers, writes, slices = {}, set(), set(), set()
    for i, word in enumerate(words):
        if words[i+1:i+3] in ([":", "string"], [":", "integer"], [":", "boolean"]):
            declared[word] = tokens[i]
            if words[i+2] == "string":
                buffers.add(word)
        if words[i:i+5] == ["silver_io", ".", "input", ".", "read_line"]:
            require(words[i+5:i+13:2] == ["(", ",", ",", ")"], "input: malformed read")
            calls[READ_LINE].append(sites[i+4])
            for k in (i+6, i+8, i+10):
                require(words[k] in declared, "input: missing read actual")
                writes.add((sites[k], declared[words[k]]))
            for ghost in ("Stop", "Bytes", "Used"):
                writes.add((sites[i+3], ghost))
        if words[i:i+3] == ["silver_io", ".", "put_line"]:
            calls["Silver_IO.Put_Line"].append(sites[i+2])
        if word in buffers and words[i+1:i+5] == ["(", "1", ".", "."] and words[i-1] != ".":
            slices.add(sites[i])
    require(calls[READ_LINE], "input: no source read")
    path = report_dir / "main~1.ali"
    before = report_dir / "phase1" / path.name
    require(path.is_file() and before.is_file() and before.read_bytes() == path.read_bytes(),
            "input: missing or inconsistent Main ALI")
    ali = path.read_bytes().decode("latin1").replace("\r\n", "\n").replace("\n. ", " ")
    require(re.findall(r"(?m)^U\s+(\S+)\s+(\S+)", ali) == [("main%b", "main.adb")],
            "input: wrong Main unit")
    # An ALI declaration belongs to the preceding X section. Its number
    # indexes the D dependency list, as does the file prefix of a call.
    dependencies = {str(i): file for i, file in enumerate(re.findall(r"(?m)^D (\S+)", ali), 1)}
    sections, entries = {}, []
    section = None
    for row in ali.splitlines():
        fields = row.split()
        if fields[:1] == ["X"]:
            require(len(fields) == 3 and dependencies.get(fields[1]) == fields[2]
                    and fields[2] not in sections, "input: inconsistent ALI file section")
            section = fields[2]
            sections[section] = fields[1]
        elif fields:
            entries.append((section, fields))
    require("main.adb" in sections, "input: missing original file in ALI")
    for name, file, declaration in ((READ_LINE, "silver_io-input.ads", "23U14*Read_Line"),
                                    ("Silver_IO.Put_Line", "silver_io.ads", "18U14*Put_Line")):
        refs = [(owner, fields[1:]) for owner, fields in entries if fields[0] == declaration]
        expected = [f"{line}s{col}" for line, col in calls[name]]
        if expected:
            expected[0] = sections["main.adb"] + "|" + expected[0]
        require(refs == ([(file, expected)] if expected else []), "input: original call references disagree")
    rows = [row.split()[2:] for row in ali.splitlines() if row.split()[:2] == ["GG", "EK_DIRECT_CALLS"]]
    require(len(rows) == 1 and rows[0][:2] == ["main", str(len(rows[0]) - 2)]
            and len(set(rows[0][2:])) == len(rows[0]) - 2
            and all(key in INPUT_CALLS and calls[INPUT_CALLS[key]] for key in rows[0][2:]),
            "input: unexpected retained calls")
    targets = {INPUT_CALLS[key] for key in rows[0][2:]}
    version = re.findall(r"(?m)^QQ SPARKVERSION FSF (16\.1\.\d+)$", ali)
    require(len(version) == 1, "input: invalid ALI producer")
    return dict(main=tokens[6], site=sites[6], writes=writes, targets=targets, slices=slices,
                version=version[0], output=bool(calls["Silver_IO.Put_Line"]))


def audit_input_main(report_dir: Path, report: dict, inventory: dict) -> None:
    """Bind retained calls to claims and Main proofs to the original Why work order."""
    require(report.get("warn_error") == [] and isinstance(report.get("proof"), list)
            and isinstance(report.get("flow"), list), "input: invalid Main report sections")
    for row in report["flow"]:
        require(isinstance(row, dict), "input: malformed Main flow")
        input_diagnostic(row, False)
    main = inventory["main"]
    targets = inventory["targets"]
    claims = {}
    if not report["flow"]:
        claims[main, "CLAIM_EFFECTS"] = {(target, "CLAIM_EFFECTS") for target in targets}
    if report["proof"]:
        claims[main, "CLAIM_AORTE"] = {(target, predicate) for target in targets
                                      for predicate in ("CLAIM_POST", "CLAIM_AORTE", "CLAIM_EFFECTS")}
    input_claims(report, claims)
    line, column = inventory["site"]
    declarations = {main: ("main.adb", line, column), READ_LINE: ("silver_io-input.ads", 23, 14),
                    "Silver_IO.Put_Line": ("silver_io.ads", 18, 14)}
    names = {key: value["name"] for key, value in report["entities"].items()}
    require(set(names.values()) == ({main} | (targets if claims else set())),
            "input: missing or extra Main dependency")
    for key, name in names.items():
        file, line, column = declarations[name]
        require(report["entities"][key]["sloc"] == [dict(file=file, line=line, column=column)],
                "input: incorrect Main declaration")
    work = why_work_order(report_dir, "main")
    orders = {}
    if work is not None:
        definition = why_definition(work, "main__subprogram_def")
        for node in why_nodes(definition[9]):
            if (check := why_check(node)) is not None:
                ident, rule, file, line, col = check
                require(rule == "VC_RANGE_CHECK" and file == "main.adb" and (line, col) in inventory["slices"]
                        and ident not in orders, "input: unexpected Main work order")
                orders[ident] = (rule, file, line, col, "range check proved")
    witnesses = []
    for check in report["proof"]:
        require(isinstance(check, dict), "input: malformed Main check")
        witnesses.append(input_diagnostic(check, True))
    require(Counter(witnesses) == Counter(orders.values()), "input: Main work orders and proofs disagree")


def audit_selected_runtime(unit: str, report: dict) -> list[tuple[tuple, str]]:
    """Check the selected runtime and return the owned proof witnesses for SARIF."""
    root = (SELECTED_RUNTIME_PACKAGES | INPUT_PACKAGES)[unit]
    owned = {root}
    spec = set()
    imports = set()
    required_posts = set()
    files = SELECTED_RUNTIME_FILES
    if unit == "silver_io-input":
        owned.add(READ_LINE)
        imports = {READ_BYTE, "Silver_Output_Libc.Set_Exit_Status"}
        files = INPUT_FILES
    elif unit in ("silver_output_libc", "silver_runtime", "silver_input_libc"):
        spec = TRUSTED_IMPORT_ENTITIES[unit]
    elif unit == "silver_io":
        required_posts = set(OUTPUT_OPERATIONS.values())
        owned |= required_posts
        imports = TRUSTED_IMPORT_ENTITIES["silver_output_libc"]
    else:
        owned |= set(ARGUMENT_OPERATIONS.values()) | {"Silver_Arguments.Is_Message"}
        required_posts = {"Silver_Arguments.First_Or_Default"}
        imports = {"Silver_Output_Libc.Set_Exit_Status", "Silver_Runtime.Argument_Count",
                   "Silver_Runtime.Argument"}
    entities = report["entities"]
    names = {key: item.get("name") for key, item in entities.items()}
    require(len(names) == len(set(names.values())) and set(names.values()) == owned | spec | imports,
            f"{unit}: unexpected selected runtime entity inventory")
    require(report["spark"] == {key: ("spec" if name in spec else "all")
                                for key, name in names.items() if name in owned | spec},
            f"{unit}: unexpected selected runtime coverage")
    for key, name in names.items():
        file = ("silver_arguments.adb" if name == "Silver_Arguments.Is_Message"
                else "silver_io-input.ads" if name in ("Silver_IO.Input", READ_LINE)
                else name.split(".")[0].lower() + ".ads")
        locations = entities[key].get("sloc")
        require(isinstance(locations, list) and len(locations) == 1 and isinstance(locations[0], dict)
                and locations[0].get("file") == file
                and all(type(locations[0].get(k)) is int and locations[0][k] > 0 for k in ("line", "column")),
                f"{unit}: unexpected selected runtime declaration")
    require(report.get("warn_error") == [], f"{unit}: unexpected selected runtime warning")
    witnesses = []
    for section in ("flow", "proof"):
        checks = report.get(section)
        require(isinstance(checks, list) and (not required_posts or bool(checks)),
                f"{unit}: missing selected runtime {section} checks")
        for check in checks:
            require(isinstance(check, dict) and type(check.get("entity")) is int and check["entity"] > 0
                    and check.get("severity") == "info" and check.get("how_proved") in ("flow", "prover", "trivial")
                    and check.get("file") in files
                    and isinstance(check.get("rule"), str) and bool(check["rule"])
                    and all(type(check.get(k)) is int and check[k] > 0 for k in ("line", "col"))
                    and not any(k in check for k in ("suppressed", "justification", "justified", "annot_kind", "justif_msg")),
                    f"{unit}: unexpected selected runtime check")
            if (section == "proof" and check["rule"] == "VC_POSTCONDITION"
                    and check["how_proved"] == "prover" and check["file"] == unit + ".ads"):
                owner = names.get(f" {check['entity']}", names.get(str(check["entity"])))
                if owner in required_posts:
                    diagnostic = (check["rule"], check["file"], check["line"], check["col"],
                                  check.get("message", {}).get("text"))
                    witnesses.append((diagnostic, owner))
    if unit in INPUT_PACKAGES:
        return audit_input_runtime(unit, report, names)
    require(required_posts == {owner for _, owner in witnesses},
            f"{unit}: missing required runtime postcondition")
    return witnesses


def application_runtime_inventory(runtime: Mapping | None, inventory: dict, *,
                                  argument: bool, package: bool) -> dict:
    """Direct operations belong to the original unit; callee output is transitive."""
    names = inventory["procedures"]
    if runtime is None:
        owner = set() if package else set(OUTPUT_OPERATIONS)
        if argument:
            owner.update(ARGUMENT_OPERATIONS)
        return dict(owner=owner, direct={p: set() for p in names},
                    unit=owner, may_output=set(), io_loaded=not package)
    require(isinstance(runtime, Mapping)
            and runtime.keys() == {"owner", "procedures", "may_output", "io_loaded"}
            and type(runtime["io_loaded"]) is bool,
            "application: invalid runtime source inventory")

    def operations(items: tuple, allowed: set) -> set:
        require(isinstance(items, tuple) and all(isinstance(op, str) and op in allowed for op in items)
                and len(set(items)) == len(items), "application: invalid direct runtime operations")
        return set(items)

    owner = operations(runtime["owner"], set() if package else
                       set(APPLICATION_OPERATIONS if argument else OUTPUT_OPERATIONS))
    require(not argument or "First_Or_Default" in owner,
            "application: argument shell requires source acquisition")
    direct = runtime["procedures"]
    require(isinstance(direct, Mapping) and direct.keys() == names.keys(),
            "application: missing or unexpected procedure runtime inventory")
    direct = {p: operations(calls, set(APPLICATION_OPERATIONS) - {"First_Or_Default"})
              for p, calls in direct.items()}
    unit = owner.union(*direct.values())
    require(not unit or runtime["io_loaded"],
            "application: direct runtime operations require an imported runtime specification")
    may_output = operations(runtime["may_output"], set(names))
    require(all(p in may_output for p, calls in direct.items() if calls & OUTPUT_OPERATIONS.keys()),
            "application: direct output missing from transitive procedure effects")
    return dict(owner=owner, direct=direct, unit=unit, may_output=may_output,
                io_loaded=runtime["io_loaded"])


def procedure_writes_formal(inventory: dict, owner: str) -> bool:
    return (bool(inventory["procedure_outputs"][owner])
            or any(mode == "in out" for _, mode in inventory["source_formals"].get(owner, ())))


def eligible_procedure_call(owner: str, callee: str, inventory: dict, *, package: bool,
                            imported: bool = False) -> bool:
    if owner == "main" and not package:
        return True
    if imported or owner not in inventory["procedure_names"] or callee not in inventory["procedures"]:
        return False
    order = tuple(inventory["procedures"])
    return order.index(callee) < order.index(inventory["spelling"][owner])


def runtime_output_target(target: str, callee: str, owner: str, inventory: dict, runtime: dict, *,
                          package: bool, imported_runtime: dict | None) -> bool:
    """Check the producer's exact global spelling and eligible procedure effects."""
    if not any(target == (ghost if runtime["io_loaded"] else "silver_io." + ghost.lower())
               for ghost in OUTPUT_GLOBALS):
        return False
    if owner == "main" and not package:
        return ((callee in OUTPUT_OPERATIONS and callee in runtime["owner"])
                or callee in runtime["may_output"]
                or (imported_runtime is not None and callee in imported_runtime["may_output"]))
    if owner not in inventory["procedure_names"]:
        return False
    name = inventory["spelling"][owner]
    if callee in OUTPUT_OPERATIONS and callee in runtime["direct"][name]:
        return True
    if name not in runtime["may_output"] or callee not in runtime["may_output"]:
        return False
    return eligible_procedure_call(owner, callee, inventory, package=package)



TASK_IDENTIFIER = r"[A-Za-z](?:[A-Za-z0-9]|_[A-Za-z0-9])*"
TASK_CEILING = "VC_CEILING_PRIORITY_PROTOCOL"
TASK_NONTERMINATION = "VC_TASK_TERMINATION"
TASK_SCALAR_CHECKS = {"VC_RANGE_CHECK", "VC_OVERFLOW_CHECK", "VC_DIVISION_CHECK"}
TASK_EFFECTS = "CLAIM_EFFECTS"
TASK_AORTE = "CLAIM_AORTE"
UNSAFE_RECORD_FIELDS = {"suppressed", "justification", "justified", "annot_kind", "justif_msg"}


# These five external declarations occur in the package entity table only.
# They are dependencies of the worker, never locally proved claim owners.
TIME_DECLARATIONS = {
    'Ada.Real_Time."+"': 73, 'Ada.Real_Time."-"': 77, "Ada.Real_Time.Clock": 69,
    "Ada.Real_Time.Milliseconds": 127, "Ada.Real_Time.Seconds": 130,
}
TIME_CALLS = tuple("ada___ada__real_time__" + name
                   for name in ("clock", "Oadd", "Osubtract", "milliseconds", "seconds"))


def static_task_inventory(sources: tuple[Path, Path, Path]) -> dict:
    """Read physical names and positions from the three selected, admitted sources."""
    require(isinstance(sources, tuple) and len(sources) == 3
            and all(isinstance(path, Path) and path.is_file() for path in sources),
            "static tasks: expected Main, package specification and package body snapshots")
    data = [path.read_bytes() for path in sources]
    require(all(unit for unit in data) and sum(map(len, data)) <= 4096,
            "static tasks: original sources exceed the shared source bound")
    lexer = re.compile(r"--[^\n]*|[A-Za-z][A-Za-z0-9_]*|[0-9]+|:=|<=|\S")
    tokens = []
    positions = []
    for unit in data:
        require(all(byte in (9, 10, 13) or 32 <= byte <= 126 for byte in unit),
                "static tasks: unsupported original source byte")
        rows = unit.decode("ascii").splitlines()
        tokens.append([(m[0].lower(), (row, m.start() + 1))
                       for row, line in enumerate(rows, 1) for m in lexer.finditer(line.expandtabs())
                       if not m[0].startswith("--")])
        positions.append({(row, column) for row, line in enumerate(rows, 1)
                          for column in range(1, len(line.expandtabs()) + 1)})

    def cursor(unit):
        offset = 0

        def take(*words):
            nonlocal offset
            items = unit[offset:offset + len(words)]
            require(len(items) == len(words) and all(
                actual == word if word is not None else re.fullmatch(TASK_IDENTIFIER, actual)
                for word, (actual, _) in zip(words, items)),
                "static tasks: unexpected original source topology")
            offset += len(words)
            return items

        def peek():
            return unit[offset][0] if offset < len(unit) else None

        def finish():
            require(offset == len(unit), "static tasks: unexpected original source suffix")

        return take, peek, finish

    pragma = ("pragma", "spark_mode", "(", "on", ")", ";")
    spec, peek, finish = cursor(tokens[1])
    package_name, package_point = spec("package", None, "is", *pragma)[1]
    object_name, object_point = spec("protected", None, "is")[1]
    singleton = package_name + "." + object_name
    owners = {package_name: package_point, singleton: object_point}
    actions = {}
    action_spellings = {}
    spec_lines = data[1].decode("ascii").expandtabs().splitlines()
    body_lines = data[2].decode("ascii").expandtabs().splitlines()
    formals, flow, calls = {}, {}, {}
    function = computing = publisher = locals_pair = None

    def spelling(lines, name, point):
        row, col = point
        return lines[row - 1][col - 1:col - 1 + len(name)]

    def formal(owner, mode):
        name, pos = spec("(", None, ":", mode, "integer", ")")[1]
        formals[owner] = spelling(spec_lines, name, pos), pos
        return name

    entry = None
    while peek() in {"procedure", "entry"}:
        kind = peek()
        name, point = spec(kind, None)[1]
        owner = singleton + "." + name
        require(owner not in owners, "static tasks: duplicate original action")
        if kind == "entry":
            require(len(actions) == 1, "static tasks: expected a single procedure before the entry")
            entry = owner
        if peek() == "(":
            require(owner == entry or (len(actions) == 2 and entry in formals),
                    "static tasks: invalid action parameters")
            formal(owner, "out" if owner == entry else "in")
            if owner != entry:
                publisher = owner
        spec(";")
        actions[name] = owner
        row, column = point
        action_spellings[owner] = spec_lines[row - 1][column - 1:column - 1 + len(name)]
        owners[owner] = point
    spec("private")
    components = {}
    initializers = []
    while peek() != "end":
        name, point = spec(None, ":")[0]
        require(name not in components, "static tasks: duplicate original component")
        mark, _ = spec(None)[0]
        require(mark in {"integer", "boolean"}, "static tasks: invalid original component mark")
        components[name] = mark
        while peek() not in {":=", ";", None}:
            spec(peek())
        spec(":=")
        first = None
        while peek() not in {";", None}:
            _, point = spec(peek())[0]
            if first is None:
                first = point
        _, after = spec(";")[0]
        require(first is not None, "static tasks: missing original component initialization")
        if mark == "integer":
            initializers.append((first, after))
    spec("end", object_name, ";")
    if formals:
        require(len(actions) == 3 and publisher and entry in formals,
                "static tasks: incomplete scalar action set")
        fn, point = spec("function", None)[1]
        function = package_name + "." + fn
        require(function not in owners and fn != package_name, "static tasks: invalid function identity")
        owners[function] = point
        action_spellings[function] = spelling(spec_lines, fn, point)
        formal(function, "in")
        spec("return", "integer", ";")
    tasks = {}
    while peek() == "task":
        name, point = spec("task", None, ";")[1]
        owner = package_name + "." + name
        require(name != package_name and owner not in owners,
                "static tasks: duplicate original task")
        tasks[name] = owner
        owners[owner] = point
    spec("end", package_name, ";")
    finish()
    require(bool(components) and (len(tasks) == 2 if function else 1 <= len(actions) <= len(tasks) <= 2),
            "static tasks: unexpected original declaration counts")

    body, peek, finish = cursor(tokens[2])
    periodic = peek() == "with"
    sites = {}
    starts = {}
    period = None
    time = ("ada", ".", "real_time")
    if periodic:
        require(not function, "static tasks: timed scalar worker")
        body("with", *time, ";")
        require(len(tasks) == len(actions) and (len(tasks) == 1 or entry is not None)
                and {package_name, object_name, *tasks}.isdisjoint({"ada", "period", "next"}),
                "static tasks: invalid periodic topology or name hiding")
    body("package", "body", package_name, "is", *pragma, "protected", "body", object_name, "is")
    action_spans = {}
    barrier = None

    def completion(kind, name, owner):
        nonlocal barrier
        _, first = body(kind, name)[0]
        if owner in formals:
            arg, pos = formals[owner]
            body("(", arg.lower(), ":", "out" if owner == entry else "in", "integer", ")")
        if owner == entry:
            barrier, _ = body("when", None)[1]
            require(components.get(barrier) == "boolean" and (not function or barrier != arg.lower()),
                    "static tasks: barrier must name a private Boolean component")
            if function:
                flow[owner, "UNINITIALIZED", "ads", pos] = f'initialization of "{arg}" proved'
        elif kind == "function":
            body("return", "integer")
            flow[owner, "SUBPROGRAM_TERMINATION", "ads", owners[owner]] = (
                f'implicit aspect Always_Terminates on "{action_spellings[owner]}" has been proved, '
                "subprogram will terminate")
        body("is")
        # An admitted action contains scalar declarations and statements. Its
        # only named closing clause is the end of this action.
        while True:
            if peek() == "end":
                body("end")
                if peek() == name:
                    _, end = body(name, ";")[-1]
                    break
            else:
                require(peek() is not None, "static tasks: missing original action completion")
                body(peek())
        action_spans[owner] = (first, end)

    for name, owner in actions.items():
        completion("entry" if owner == entry else "procedure", name, owner)
    body("end", object_name, ";")
    if function:
        completion("function", fn, function)
    targets = {}
    producer = None
    for name, owner in tasks.items():
        body("task", "body", name, "is")
        if function and peek() != "begin":
            require(computing is None, "static tasks: multiple computing workers")
            computing = owner
            request, request_pos = body(None, ":", "integer", ";")[0]
            result, result_pos = body(None, ":", "integer", ";")[0]
            require(request != result and {request, result}.isdisjoint({package_name, object_name, fn, *tasks}),
                    "static tasks: ambiguous private worker locals")
            locals_pair = (request, result)
            for local, pos in ((request, request_pos), (result, result_pos)):
                flow[owner, "UNINITIALIZED", "adb", pos] = (
                    f'initialization of "{spelling(body_lines, local, pos)}" proved')
        timed = periodic and peek() == "use"
        if timed:
            require(producer is None, "static tasks: multiple timed workers")
            producer = owner
            body("use", "type", *time, ".", "time", ";")
            body("period", ":", "constant", *time, ".", "time_span", ":=")
            starts["milliseconds"] = body(*time)[0][1]
            sites["milliseconds"] = body(".", "milliseconds", "(")[0][1]
            literal = peek()
            require(literal is not None and re.fullmatch("[1-9][0-9]{0,9}", literal)
                    and int(literal) <= 2147483647, "static tasks: invalid period")
            period = int(literal)
            body(literal, ")", ";", "next", ":", *time, ".", "time", ":=", *time, ".", "clock", ";")
        body("begin", "loop")
        if timed:
            body("if", "next", "<=")
            starts["margin"] = starts["period"] = body(*time, ".", "time_last")[0][1]
            sites["margin"] = body("-")[0][1]
            starts["seconds"] = body(*time)[0][1]
            sites["seconds"] = body(".", "seconds", "(", "15811200", ")")[0][1]
            sites["period"] = body("-", "period", "then", "next", ":=")[0][1]
            starts["addition"] = body("next")[0][1]
            sites["addition"] = body("+", "period", ";", "delay", "until", "next", ";")[0][1]
        acquisition = body(object_name, ".", None)
        target, _ = acquisition[2]
        if owner == computing:
            require(actions.get(target) == entry, "static tasks: wrong receive operation")
            body("(", request, ")", ";")
            compute = body(result, ":=", fn, "(", request, ")", ";")
            publish = body(object_name, ".", publisher.rsplit(".", 1)[1], "(", result, ")", ";")
            calls[owner] = ((entry, acquisition[0][1]), (function, compute[0][1]), (publisher, publish[0][1]))
        else:
            body(";")
            if function:
                require(target == next(iter(actions)), "static tasks: wrong feeder action")
                calls[owner] = ((actions[target], acquisition[0][1]),)
        if timed:
            body("end", "if", ";")
        body("end", "loop", ";", "end", name, ";")
        require(target in actions, "static tasks: unknown original task acquisition")
        require(timed == (periodic and actions[target] != entry),
                "static tasks: only the procedure caller must be timed in a periodic package")
        targets[owner] = actions[target]
    body("end", package_name, ";")
    finish()
    if entry is not None:
        require(list(targets.values()).count(entry) == 1,
                "static tasks: expected exactly one caller of the protected entry")
    require(set(targets.values()) == set(actions.values()) - {publisher},
            "static tasks: unused original action")

    main, _, finish = cursor(tokens[0])
    _, main_point = main("with", package_name, ";", "procedure", "main", "is", *pragma,
                         "begin", "null", ";", "end", "main", ";")[4]
    finish()
    stem = package_name if len(package_name) <= 64 else "pkg_unit"
    require(tuple(path.name for path in sources) == ("main.adb", stem + ".ads", stem + ".adb"),
            "static tasks: wrong physical source snapshot names")
    return dict(package=package_name, singleton=singleton, stem=stem, owners=owners, main=main_point,
                actions=action_spans, action_spellings=action_spellings, targets=targets,
                entry=entry, barrier=barrier, initializers=initializers, producer=producer,
                function=function, computing=computing, publisher=publisher, flow=flow,
                formals=formals, calls=calls, locals_pair=locals_pair,
                period=period, time_sites=sites,
                time_lines={point: starts[key][0] for key, point in sites.items()},
                points=dict(zip((path.name for path in sources), positions)))


def static_task_symbols(inventory: dict) -> dict[str, str]:
    singleton = inventory["singleton"]
    instance = singleton.replace(".", "__")
    return {
        **{owner: owner.replace(".", "__") + "TK" for owner in inventory["targets"]},
        **{owner: (owner.replace(".", "__") if owner == inventory["function"] else
                   instance + "T__" + owner.rsplit(".", 1)[1]) for owner in inventory["actions"]},
        singleton: instance + "T",
    }


def check_entry_globals(rows: list[tuple[str, ...]], inventory: dict, *, main: bool) -> None:
    """Check the source-selected entry call set of every owner, including Main."""
    entry = inventory["entry"]
    symbols = static_task_symbols(inventory)
    # GNAT uses the object's name for the queue, and its protected type
    # (with an extra T) for the callable action.
    queue = entry.replace(".", "__")
    expected = {"main": ("E_PROCEDURE", ("0",))} if main else {
        inventory["package"]: ("E_PACKAGE", ("0",)),
        **{symbols[action]: ("E_ENTRY" if action == entry else "E_PROCEDURE", ("0",))
           for action in inventory["actions"]},
        **{symbols[worker]: ("E_TASK_TYPE", ("1", queue) if target == entry else ("0",))
           for worker, target in inventory["targets"].items()},
    }
    for row in rows:
        if row[1] != "EK_GLOBALS":
            continue
        require(len(row) >= 12 and row[2] in expected,
                "static tasks: missing, duplicate or unknown entry graph owner")
        kind, calls = expected.pop(row[2])
        suffix = ("ENTRY_CALLS", *calls, "SUSPENDS_ON", "0", "UNSYNCH_ACCESSES", "0")
        require(row[3:6] == ("local", "FALSE", kind) and row.count("ENTRY_CALLS") == 1
                and row[-len(suffix):] == suffix, "static tasks: inconsistent entry call set")
    require(not expected, "static tasks: incomplete entry graph")


def periodic_ali(rows: list[tuple[str, ...]], inventory: dict, worker: str, action: str) -> None:
    """Check the actual clock state, effect sets and ordered acquisition chain."""
    unit = inventory["package"]
    obj = inventory["singleton"].replace(".", "__")
    clock = "ada___ada__real_time__clock_time"
    inputs = tuple(sorted((clock, obj)))
    dependencies = [
        ("EK_TASK_INSTANCE", worker, worker[:-2], "1"),
        ("EK_DIRECT_CALLS", worker, "6", *sorted((action, *TIME_CALLS))),
        ("EK_PROOF_DEPENDENCIES", worker, "1", "ada___ada__real_time__milliseconds"),
        ("EK_LOCKING_CALL", worker, obj, action),
        ("EK_GLOBALS", worker, "local", "FALSE", "E_TASK_TYPE", "ORIGIN_FLOW", "1", unit,
         "proper_proof_in", "0", "proper_input", "2", *inputs, "proper_output", "1", obj,
         "refined_proof_in", "0", "refined_input", "2", *inputs, "refined_output", "1", obj,
         "calls_proof", "0", "calls", "0", "calls_conditional", "0", "ENTRY_CALLS", "0",
         "SUSPENDS_ON", "0", "UNSYNCH_ACCESSES", "0"),
    ]
    symbols = static_task_symbols(inventory)
    chains = {worker: dependencies}
    entry = inventory["entry"]
    if entry is not None:
        peer, = (symbols[name] for name, target in inventory["targets"].items() if target == entry)
        chains[peer] = [
            ("EK_TASK_INSTANCE", peer, peer[:-2], "1"),
            ("EK_DIRECT_CALLS", peer, "1", symbols[entry]),
            ("EK_PROOF_DEPENDENCIES", peer, "0"),
            ("EK_LOCKING_CALL", peer, obj, symbols[entry]),
            ("EK_GLOBALS", peer, "local", "FALSE", "E_TASK_TYPE", "ORIGIN_FLOW", "1", unit,
             "proper_proof_in", "0", "proper_input", "1", obj, "proper_output", "1", obj,
             "refined_proof_in", "0", "refined_input", "1", obj, "refined_output", "1", obj,
             "calls_proof", "0", "calls", "0", "calls_conditional", "0",
             "ENTRY_CALLS", "1", entry.replace(".", "__"), "SUSPENDS_ON", "0", "UNSYNCH_ACCESSES", "0"),
        ]
    synchronized = sorted([obj, clock, *(name[:-2] for name in chains)])
    other = [
        ("EK_PROOF_DEPENDENCIES", unit, "0"),
        *(("EK_PROOF_DEPENDENCIES", symbols[name], "0") for name in inventory["actions"]),
        ("EK_REMOTE_STATES", "1", clock), ("EK_PREDEF_INIT_ENTITIES", "1", clock),
        ("EK_VOLATILES", "AR", "2", *inputs, "AW", "2", *inputs, "ER", "0", "EW", "0"),
        ("EK_SYNCHRONIZED", str(len(synchronized)), *synchronized),
    ]
    # Iteration order is immaterial within each set. Keep its size and
    # multiplicity, and preserve the order of each worker's records.
    sets = {"EK_VOLATILES": [(3, 5), (7, 9)], "EK_SYNCHRONIZED": [(2, 2 + len(synchronized))]}
    timed_sets = {"EK_DIRECT_CALLS": [(3, 9)], "EK_GLOBALS": [(12, 14), (21, 23)]}
    kinds = {row[0] for row in other}
    observed = {name: [] for name in chains}
    metadata = []
    for _, kind, *fields in rows:
        entity = fields[0] if fields else None
        task = ((entity in chains and kind in {"EK_DIRECT_CALLS", "EK_PROOF_DEPENDENCIES", "EK_GLOBALS"})
                or kind in {"EK_LOCKING_CALL", "EK_TASK_INSTANCE"}
                or (kind == "EK_GLOBALS" and fields[3:4] == ["E_TASK_TYPE"]))
        if not task and kind not in kinds:
            continue
        require(not task or entity in chains, "static tasks: unknown worker in ALI")
        row = [kind, *fields]
        blocks = timed_sets if task and entity == worker else sets
        for first, after in blocks.get(kind, []):
            row[first:after] = sorted(row[first:after])
        (observed[entity] if task else metadata).append(tuple(row))
    require(observed == chains and Counter(metadata) == Counter(other),
            "static tasks: inconsistent periodic ALI proof, call or effect records")


def scalar_worker_ali(rows: list[tuple[str, ...]], inventory: dict, *, main: bool) -> None:
    """Match each owner's ordered ALI records and the complete singleton metadata."""
    package = inventory["package"]
    obj = inventory["singleton"].replace(".", "__")
    symbols = static_task_symbols(inventory)
    objects = sorted([obj, *(symbols[name][:-2] for name in inventory["targets"])])
    queue = inventory["entry"].replace(".", "__")
    chains = {}
    tail = ("calls_proof", "0", "calls", "0", "calls_conditional", "0")

    def chain(owner, kind, direct=()):
        root = kind == "E_PACKAGE"
        task = kind == "E_TASK_TYPE"
        computing = task and len(direct) == 3
        symbol = symbols.get(owner, owner)
        result = []
        if task:
            result.append(("EK_TASK_INSTANCE", symbol, symbol[:-2], "1"))
        result.extend([("EK_DIRECT_CALLS", symbol, str(len(direct)), *sorted(direct)),
                       ("EK_PROOF_DEPENDENCIES", symbol, "0")])
        if task:
            # GNAT groups locks by object prefix. The first acquisition
            # names the entry, even though publication locks again.
            result.append(("EK_LOCKING_CALL", symbol, obj, direct[0]))
        flags = () if task or kind == "E_ENTRY" else (
            "FALSE" if main or kind == "E_FUNCTION" else "TRUE",)
        scope = ("0",) if main or root else ("1", package)
        state = ("1", obj) if task else ("0",)
        globals_row = ["EK_GLOBALS", symbol, "local", "FALSE", kind, *flags, "ORIGIN_FLOW", *scope]
        for mode in ("proper_", "refined_"):
            globals_row.extend((mode + "proof_in", "0", mode + "input", *state, mode + "output", *state))
        if root:
            globals_row.extend(("initializes", "3", *objects, "refined_initializes", "3", *objects))
        globals_row.extend(tail)
        if root:
            globals_row.extend(("local_packages", "0", "local_var", "3", *objects))
        if not task:
            globals_row.extend(("TRUE" if root or kind == "E_FUNCTION" else "FALSE", "FALSE", "FALSE",
                                "FALSE", "FALSE" if root else "TRUE", "FALSE"))
        entries = ("1", queue) if computing else ("0",)
        globals_row.extend(("ENTRY_CALLS", *entries, "SUSPENDS_ON", "0", "UNSYNCH_ACCESSES", "0"))
        result.append(tuple(globals_row))
        chains[symbol] = result

    other = []
    if main:
        chain("main", "E_PROCEDURE")
    else:
        chain(package, "E_PACKAGE")
        for action in inventory["actions"]:
            chain(action, "E_ENTRY" if action == inventory["entry"] else
                  "E_FUNCTION" if action == inventory["function"] else "E_PROCEDURE")
        for owner, calls in inventory["calls"].items():
            chain(owner, "E_TASK_TYPE", tuple(symbols[name] for name, _ in calls))
        other = [("EK_MAX_QUEUE_LENGTH", queue, "0"), ("EK_PROTECTED_INSTANCE", obj, "DEFAULT_PRIO"),
                 ("EK_VOLATILES", "AR", "1", obj, "AW", "1", obj, "ER", "0", "EW", "0"),
                 ("EK_SYNCHRONIZED", "3", *objects)]

    observed = {owner: [] for owner in chains}
    metadata = []
    other_kinds = {row[0] for row in other}
    for _, kind, *fields in rows:
        if kind in {"EK_FLOW_SCOPE", "EK_END_MARKER"}:
            continue
        if kind == "EK_SYNCHRONIZED":
            fields[1:] = sorted(fields[1:])
        if kind in other_kinds:
            metadata.append((kind, *fields))
            continue
        require(fields and fields[0] in chains, "static tasks: unexpected scalar ALI owner")
        if kind == "EK_DIRECT_CALLS":
            fields[2:] = sorted(fields[2:])
        if kind == "EK_GLOBALS" and fields[0] == package:
            for index in (21, 26, 39):
                fields[index:index + 3] = sorted(fields[index:index + 3])
        observed[fields[0]].append((kind, *fields))
    require(observed == chains and Counter(metadata) == Counter(other),
            "static tasks: inconsistent scalar worker ALI records")


def static_task_ali(report_dir: Path, inventory: dict) -> str:
    """Check the exact source-derived direct calls, task instances and lock rows."""
    package, stem = inventory["package"], inventory["stem"]
    instance = inventory["singleton"].replace(".", "__")
    symbols = static_task_symbols(inventory)
    targets = {symbols[worker]: symbols[action] for worker, action in inventory["targets"].items()}
    package_rows = [
        ("EK_DIRECT_CALLS", package, "0"),
        ("EK_PROTECTED_INSTANCE", instance, "DEFAULT_PRIO"),
    ]
    package_rows.extend(("EK_DIRECT_CALLS", symbols[action], "0") for action in inventory["actions"])
    periodic = bool(inventory["time_sites"])
    for worker, action in targets.items():
        if periodic:
            continue
        package_rows.extend((("EK_TASK_INSTANCE", worker, worker[:-2], "1"),
                             ("EK_DIRECT_CALLS", worker, "1", action),
                             ("EK_LOCKING_CALL", worker, instance, action)))
    if inventory["entry"] is not None:
        package_rows.append(("EK_MAX_QUEUE_LENGTH", inventory["entry"].replace(".", "__"), "0"))
    kinds = {row[0] for row in package_rows} | {"EK_MAX_QUEUE_LENGTH"}
    versions, spec_checksums = set(), set()
    for unit, physical, expected in (("main", "main", [("EK_DIRECT_CALLS", "main", "0")]),
                                     (package, stem, package_rows)):
        filename = physical + "~1.ali"
        before = report_dir / "phase1" / filename
        after = report_dir / filename
        require(before.is_file() and after.is_file(), "static tasks: missing indexed ALI")
        contents = before.read_bytes()
        require(contents == after.read_bytes() and b"\0" not in contents,
                "static tasks: inconsistent or malformed indexed ALI")
        rows = []
        for line in contents.split(b"\n"):
            parts = re.findall(rb"[^ \t\r]+", line)
            if parts:
                absolute = len(parts) >= 2 and parts[0] == b"D" and parts[1].startswith((b"/", b'"/'))
                require(line.isascii() or absolute, "static tasks: non-ASCII ALI evidence")
                rows.append(tuple(part.decode("latin-1") for part in parts))
        headers = [row for row in rows if row[0] == "QQ"]
        require(len(headers) == 1 and len(headers[0]) == 4
                and headers[0][:3] == ("QQ", "SPARKVERSION", "FSF")
                and len(headers[0][3]) <= 4096 + 16
                and re.fullmatch(r"16\.1\.(?:0|[1-9][0-9]*)", headers[0][3]),
                "static tasks: invalid ALI proof version")
        header, = headers
        versions.add(header[3])
        proof_rows = rows[rows.index(header) + 1:]
        require(bool(proof_rows) and all(len(row) >= 2 and row[0] == "GG" for row in proof_rows)
                and proof_rows[-1] == ("GG", "EK_END_MARKER")
                and all(row[1] != "EK_END_MARKER" for row in proof_rows[:-1])
                and all(row[0] != "GG" for row in rows[:rows.index(header)]),
                "static tasks: malformed ALI proof section")
        originals = [(unit + "%b", physical + ".adb")]
        if unit == package:
            originals.append((unit + "%s", stem + ".ads"))
        units = [row for row in rows if row[0] == "U"]
        require(all(len(row) >= 4 for row in units) and [row[1:3] for row in units] == originals,
                "static tasks: ALI selects the wrong original sources")
        dependencies = [row for row in rows if row[0] == "D"]
        require(all(len(row) >= 2 for row in dependencies), "static tasks: malformed dependency")
        specs = [row for row in dependencies if row[1] == stem + ".ads"]
        require(len(specs) == 1 and len(specs[0]) == 5 and specs[0][4] == package + "%s"
                and re.fullmatch(r"[0-9a-fA-F]{8}", specs[0][3])
                and rows.index(units[-1]) < rows.index(specs[0]) < rows.index(header),
                "static tasks: missing or malformed original specification dependency")
        spec_checksums.add(specs[0][3])
        if inventory["function"]:
            scalar_worker_ali(proof_rows, inventory, main=unit == "main")
            continue
        if periodic:
            worker = symbols[inventory["producer"]]
            if unit == package:
                periodic_ali(proof_rows, inventory, worker, targets[worker])
                # Both direct-call rows were checked in their ordered chains.
                # A worker cannot own an object or queue.
                proof_rows = [row for row in proof_rows
                              if not (row[1] == "EK_DIRECT_CALLS" and row[2:3] and row[2] in targets)]
            else:
                require([row for row in proof_rows if row[1] in {
                    "EK_TASK_INSTANCE", "EK_LOCKING_CALL", "EK_PROOF_DEPENDENCIES",
                    "EK_REMOTE_STATES", "EK_PREDEF_INIT_ENTITIES", "EK_VOLATILES", "EK_SYNCHRONIZED"
                } or (row[1] == "EK_GLOBALS"
                      and ((row[2:3] and row[2] in targets) or row[5:6] == ("E_TASK_TYPE",)))]
                        == [("GG", "EK_PROOF_DEPENDENCIES", "main", "0")],
                        "static tasks: inconsistent periodic Main ALI")
        actual = Counter(row[1:] for row in proof_rows if row[1] in kinds)
        require(actual == Counter(expected), "static tasks: ALI task instances, direct calls or locks disagree")
        if inventory["entry"] is not None:
            check_entry_globals(proof_rows, inventory, main=unit == "main")
        if unit == package and not periodic:
            for worker, action in targets.items():
                require(proof_rows.index(("GG", "EK_DIRECT_CALLS", worker, "1", action))
                        < proof_rows.index(("GG", "EK_LOCKING_CALL", worker, instance, action)),
                        "static tasks: ALI locking edge precedes its direct call")
    require(len(versions) == 1 and len(spec_checksums) == 1,
            "static tasks: ALI versions or specification dependencies disagree")
    return versions.pop()


def why_tag(node, tag: str, size: int) -> bool:
    return isinstance(node, list) and len(node) >= size and node[0] == tag


def why_nodes(term):
    pending = [term]
    while pending:
        node = pending.pop()
        if isinstance(node, list):
            yield node
            pending.extend(item for item in reversed(node) if isinstance(item, list))


def why_check(node, *, action_span=None, time_lines=None):
    if not why_tag(node, "W_LOC_LABEL", 5) or not why_tag(node[4], "W_LABEL", 5):
        return None
    labels = node[4][3]
    if not isinstance(labels, list) or "vc:annotation" not in labels:
        return None
    checks = [tag for tag in labels if isinstance(tag, str) and tag.startswith("GP_Check:")]
    require(len(checks) == 1, "static tasks: ambiguous Why check label")
    match = re.fullmatch(r"GP_Check:(0|[1-9][0-9]*):(VC_[A-Z_]+):([^:]+):([1-9][0-9]*):([1-9][0-9]*)",
                         checks[0])
    require(match is not None, "static tasks: malformed Why check label")
    check_id, rule, file, line, column = match.groups()
    # W_LOC_LABEL records Safe_First_Sloc. GP_Check uses the operator's
    # Sloc for a scalar expression, which can start on an earlier line.
    location = node[3]
    first = int(line)
    if time_lines is not None and rule == "VC_RANGE_CHECK":
        first = time_lines.get((int(line), int(column)))
        require(first is not None and location == [file, first],
                "static tasks: wrong periodic expression start")
    require(isinstance(location, list) and len(location) == 2 and location[0] == file
            and type(location[1]) is int and
            (location[1] == first if action_span is None else
             action_span[0][0] <= location[1] <= int(line) <= action_span[1][0]),
            "static tasks: inconsistent Why check location")
    return check_id, rule, file, int(line), int(column)


def why_identifier(term):
    if not why_tag(term, "W_IDENTIFIER", 4) or not why_tag(term[3], "W_NAME", 6):
        return None, None
    name = term[3]
    module = name[5]
    return name[3], module[4] if why_tag(module, "W_MODULE", 5) else None


def why_work_order(report_dir: Path, symbol: str) -> dict | None:
    # GNAT truncates the work order filename, while the theory retains its
    # complete owner identity.
    ordinary = symbol if len(symbol) <= 54 else hashlib.sha1(symbol.encode("ascii")).hexdigest()[:20] + "-" + symbol[-33:]
    return read_main_work_order(report_dir / (ordinary + ".gnat-json"), task=True)


def why_definition(tree: dict, theory_name: str) -> list:
    theories = [theory for theory in tree["theory_declarations"]
                if why_tag(theory, "W_THEORY_DECLARATION", 5) and isinstance(theory[4], str)
                and theory[4].isascii() and theory[4].lower() == theory_name.lower()
                and isinstance(theory[3], list)]
    require(len(theories) == 1, "static tasks: missing or duplicate original Why theory")
    definitions = [decl for decl in theories[0][3] if why_tag(decl, "W_FUNCTION_DECL", 10)
                   and why_identifier(decl[3]) == ("def", None)]
    require(len(definitions) == 1, "static tasks: missing or duplicate original Why definition")
    return definitions[0]


# GNATprove 16.1, why-keywords.adb Update_Keywords and the six additional
# names in gnat2why-util.adb. Avoid_Why3_Keyword appends two underscores
# only to the short name. Keep expanded modules and filenames unchanged.
WHY_KEYWORDS = frozenset("""
abstract absurd alias any as assert assume at axiom begin break by check clone coinductive
constant continue diverges do done downto else end ensures epsilon exception exists export false
float for forall fun function ghost goal if import in inductive invariant label lemma let match
meta module mutable not old partial predicate private pure raise raises range reads rec ref
requires return returns scope so then theory to true try type use val variant while with writes
bool int real unit result string
""".split())


def scalar_worker_calls(loop: list, calls: list, owner: str, inventory: dict, symbols: dict) -> None:
    """Recover the three ordered program calls and both private data paths."""
    expected = inventory["calls"][owner]
    require(len(calls) == len(expected), "static tasks: wrong scalar worker call count")
    # Preserve node identity and enclosing assignment when following loop[6].
    context = {}
    pending = [(loop[6], None, None)]
    while pending:
        node, location, parent = pending.pop()
        if why_tag(node, "W_LOC_LABEL", 5):
            location = node[3]
        if why_tag(node, "W_CALL", 5):
            context[id(node)] = location, parent
        if isinstance(node, list):
            pending.extend((child, location, node) for child in node if isinstance(child, list))

    def short(name):
        return name + "__" if name in WHY_KEYWORDS else name

    def symbol_is(node, name, module):
        actual, where = why_identifier(node)
        return (isinstance(actual, str) and actual.isascii() and actual.lower() == short(name)
                and isinstance(where, str) and where.isascii() and where.lower() == module.lower())

    def local(node, name):
        return symbol_is(node, name, symbols[owner] + "__" + name)

    request, candidate = inventory["locals_pair"]
    for call, (target, (line, _)) in zip(calls, expected):
        location, parent = context.get(id(call), (None, None))
        require(location == [inventory["stem"] + ".adb", line] and type(location[1]) is int
                and symbol_is(call[3], target.rsplit(".", 1)[1], symbols[target] + "___program_fun")
                and isinstance(call[4], list), "static tasks: misplaced or incorrect scalar worker call")
        args = call[4]
        if target == inventory["function"]:
            require(why_tag(parent, "W_ASSIGNMENT", 5) and parent[4] is call
                    and local(parent[3], candidate) and len(args) == 1
                    and why_tag(args[0], "W_DEREF", 4) and local(args[0][3], request),
                    "static tasks: wrong private computation or result")
            continue
        require(args and why_identifier(args[0]) == ("self__", None),
                "static tasks: missing protected object argument")
        if target == inventory["entry"]:
            valid = len(args) == 2 and local(args[1], request)
        elif target == inventory["publisher"]:
            valid = len(args) == 2 and why_tag(args[1], "W_DEREF", 4) and local(args[1][3], candidate)
        else:
            valid = len(args) == 1
        require(valid, "static tasks: incorrect scalar action arguments")


def static_task_work(report_dir: Path, inventory: dict) -> dict[str, Counter]:
    """Check worker work orders and recover scalar checks independently of .spark."""
    expected: dict[str, Counter] = {}
    spec = inventory["stem"] + ".ads"
    symbols = static_task_symbols(inventory)
    require(why_work_order(report_dir, "main") is None, "static tasks: unexpected Main Why work order")
    # GNAT assigns check IDs across the package, including worker and
    # protected-action work orders. Repeated scalar terms for one check
    # are collapsed below before testing IDs across distinct obligations.
    check_ids: set[str] = set()

    def record_id(check):
        require(check[0] not in check_ids, "static tasks: duplicate Why check ID")
        check_ids.add(check[0])

    for ordinal, (owner, target) in enumerate(inventory["targets"].items(), 1):
        symbol = symbols[owner]
        tree = why_work_order(report_dir, symbol)
        require(tree is not None, "static tasks: missing worker Why work order")
        definition = why_definition(tree, symbol + "__task_body")
        point = inventory["owners"][owner]
        post = why_check(definition[7])
        require(post is not None and post[1:] == (TASK_NONTERMINATION, spec, *point)
                and why_tag(definition[7][4][4], "W_LITERAL", 4)
                and type(definition[7][4][4][3]) is int and definition[7][4][4][3] == 1,
                "static tasks: invalid nontermination Why postcondition")
        body = list(why_nodes(definition[9]))
        timing = inventory["time_sites"] if owner == inventory["producer"] else {}
        # Safe_First_Sloc points at the first operand, even across comments
        # and newlines. The check label must still identify the exact operator.
        checks = [(node, check) for node in body
                  if (check := why_check(node, time_lines=inventory["time_lines"])) is not None]
        record_id(post)
        for _, check in checks:
            record_id(check)
        ranges = Counter()
        if timing:
            ranges = Counter(("VC_RANGE_CHECK", inventory["stem"] + ".adb", *point)
                             for point in timing.values())
            # EW_Assert is 0. A label on an assumption does not discharge a check.
            proved = [node[3] for node in body if why_tag(node, "W_ASSERT", 5)
                      and type(node[4]) is int and node[4] == 0]
            timed = [(node, check) for node, check in checks if check[1] == "VC_RANGE_CHECK"]
            # The original task bodies match their declarations. Each contains
            # one loop and the protected actions cannot contain a loop.
            loop = f"L_{ordinal}_loop__if__"
            comparison = loop + "cmp__call_Osubtract"
            shapes = {
                timing["milliseconds"]: "period_decl__call_milliseconds",
                timing["seconds"]: comparison + "__call_Osubtract__call_seconds",
                timing["margin"]: comparison + "__call_Osubtract",
                timing["period"]: comparison,
                timing["addition"]: loop + "next_assign__call_Oadd",
            }
            require(Counter(check[1:] for _, check in timed) == ranges
                    and all([tag for tag in node[4][3] if isinstance(tag, str) and tag.startswith("GP_Shape:")]
                            == ["GP_Shape:" + shapes[check[-2:]]] for node, check in timed)
                    and all(any(node is assertion for assertion in proved) for node, _ in timed),
                    "static tasks: missing or misplaced periodic Why assertion")
            checks = [(node, check) for node, check in checks if check[1] != "VC_RANGE_CHECK"]
        # EW_Check is 1. EW_Assume has the same payload but supplies no proof.
        assertions = [node[3] for node in body if why_tag(node, "W_ASSERT", 5)
                      and type(node[4]) is int and node[4] == 1]
        require(len(checks) == 1 and any(checks[0][0] is assertion for assertion in assertions)
                and checks[0][1][1:] == (TASK_CEILING, spec, *point),
                "static tasks: missing or misplaced ceiling Why assertion")
        ceiling = checks[0][0][4][4]
        require(why_tag(ceiling, "W_CALL", 5) and why_identifier(ceiling[3]) == ("<=", "Int")
                and isinstance(ceiling[4], list)
                and [why_identifier(arg) for arg in ceiling[4]] == [("last", "System__priority")] * 2,
                "static tasks: unexpected default-priority ceiling operands")
        calls = [node for node in body if why_tag(node, "W_CALL", 5)
                 and isinstance(module := why_identifier(node[3])[1], str)
                 and module.lower().endswith("___program_fun")]
        loops = [node for node in body if why_tag(node, "W_LOOP", 7)]
        if timing:
            require(len(calls) == 2 and len(loops) == 1
                    and why_identifier(calls[0][3]) == ("clock", "Ada___ada__real_time__clock___program_fun")
                    and body.index(calls[0]) < body.index(loops[0])
                    and all((body.index(node) < body.index(calls[0]) if check[-2:] == timing["milliseconds"]
                             else any(part is node for part in why_nodes(loops[0])))
                            for node, check in timed),
                    "static tasks: incorrect periodic clock read or loop")
            calls = calls[1:]
        if inventory["function"]:
            require(len(loops) == 1, "static tasks: expected one scalar worker loop")
            scalar_worker_calls(loops[0], calls, owner, inventory, symbols)
        else:
            require(len(calls) == len(loops) == 1 and any(node is calls[0] for node in why_nodes(loops[0][6])),
                    "static tasks: expected one Why acquisition inside the worker loop")
            name, module = why_identifier(calls[0][3])
            short = target.rsplit(".", 1)[1]
            if short in WHY_KEYWORDS:
                short += "__"
            require(isinstance(name, str) and name.isascii() and name.lower() == short
                    and module.isascii() and module.lower() == symbols[target].lower() + "___program_fun",
                    "static tasks: Why worker acquisition disagrees with original source")
        expected[owner] = ranges + Counter({(TASK_NONTERMINATION, spec, *point): 1, (TASK_CEILING, spec, *point): 1})
    for owner in (*inventory["actions"], inventory["singleton"]):
        symbol = symbols[owner]
        tree = why_work_order(report_dir, symbol)
        if tree is None:
            expected[owner] = Counter()
            continue
        suffix = "__subprogram_def" if owner in inventory["actions"] else "__protected_type"
        terms = why_definition(tree, symbol + suffix)[9]
        span = inventory["actions"].get(owner)
        checks = {check for node in why_nodes(terms) if (check := why_check(node, action_span=span)) is not None}
        require(bool(checks), "static tasks: invalid scalar Why work order")
        for check in checks:
            record_id(check)
        expected[owner] = Counter(check[1:] for check in checks)
    require(why_work_order(report_dir, inventory["package"]) is None,
            "static tasks: unexpected package elaboration Why work order")
    return expected


def static_task_advisory(rule: str, message: str, spec: bool, action: str) -> bool:
    def named(pattern: str) -> bool:
        match = re.fullmatch(pattern, message)
        return match is not None and len(match[1]) <= 4096

    if spec:
        return ((rule == "UNUSED_VARIABLE" and named(rf'unused variable "({TASK_IDENTIFIER})"'))
                or (rule == "INEFFECTIVE" and message == f'subprogram "{action}" has no effect'))
    return ((rule == "DEAD_CODE" and message == "this statement is never reached")
            or (rule == "INEFFECTIVE"
                and (message in {"unused assignment", "statement has no effect"}
                     or named(rf'initialization of "({TASK_IDENTIFIER})" has no effect'))))


def audit_static_task_report(unit: str, report: dict, summary: tuple[int, int], inventory: dict,
                             work: dict[str, Counter]) -> tuple[list, list, list, list, int, int]:
    """Audit exact static-task claims, proof coverage and source-scoped advisories."""
    main = unit == "main"
    declarations = {"main": inventory["main"]} if main else inventory["owners"]
    stem = "main" if main else inventory["stem"]
    spec = stem + (".adb" if main else ".ads")
    body = stem + ".adb"
    require(report.get("progress") == "PROGRESS_PROOF" and report.get("stop_reason") == "STOP_REASON_NONE"
            and all(report.get(key) == [] for key in ("skip_flow_proof", "skip_proof", "pragma_assume")),
            f"{unit}: incomplete static task analysis")
    entities = report.get("entities")
    external = TIME_DECLARATIONS if not main and inventory["time_sites"] else {}
    require(isinstance(entities, dict) and len(entities) == len(declarations) + len(external)
            and summary == (len(declarations), len(declarations)),
            f"{unit}: unexpected static task entity coverage")
    owners, covered = {}, {}
    for key, entity in entities.items():
        require(re.fullmatch(r" ?[1-9][0-9]*", key) and isinstance(entity, dict)
                and isinstance(entity.get("name"), str) and entity["name"].isascii(),
                f"{unit}: invalid static task entity")
        spelling = entity["name"]
        name = spelling.lower()
        number = int(key)
        require(number not in owners and (name in declarations or spelling in external),
                f"{unit}: unexpected or duplicate static task owner")
        if spelling in external:
            file, line, column = "a-reatim.ads", external[spelling], 13
        else:
            covered[key] = "all"
            file, (line, column) = spec, declarations[name]
        locations = entity.get("sloc")
        require(isinstance(locations, list) and len(locations) == 1 and isinstance(locations[0], dict)
                and all(type(locations[0].get(field)) is int for field in ("line", "column"))
                and locations == [{"file": file, "line": line, "column": column}],
                f"{unit}: static task entity location disagrees with original source")
        owners[number] = spelling
    require(report.get("spark") == covered
            and {name.lower() for name in owners.values()} == declarations.keys() | {n.lower() for n in external},
            f"{unit}: missing original static task owner")

    def resolve(value) -> str:
        require(type(value) is int and value in owners, f"{unit}: unknown static task owner reference")
        return owners[value]

    def diagnostic(record):
        position = (record.get("line"), record.get("col"))
        file = record.get("file")
        message = record.get("message")
        require(isinstance(file, str) and file in {spec, body}
                and all(type(value) is int for value in position)
                and position in inventory["points"][file]
                and isinstance(record.get("rule"), str)
                and isinstance(message, dict) and type(message.get("text")) is str,
                f"{unit}: malformed static task diagnostic")
        return record["rule"], file, *position, message["text"]

    for section in ("flow", "proof", "warn_error", "assumptions"):
        require(isinstance(report.get(section), list)
                and all(isinstance(item, dict) for item in report[section]),
                f"{unit}: missing or malformed static task {section} records")
    require(not main or not any(report[section] for section in ("flow", "proof", "warn_error")),
            "static tasks: null Main has diagnostics")

    diagnostics = []
    warnings = []
    reassociations = []
    affected = set()
    witnesses = []
    remaining = {} if main else inventory["flow"].copy()
    for record in report["flow"]:
        spelling = resolve(record.get("entity"))
        owner = spelling.lower()
        rule, file, line, col, message = item = diagnostic(record)
        point = line, col
        require(record.get("how_proved") == "flow"
                and record.get("unproved_status") == {"status": "unknown"}
                and not UNSAFE_RECORD_FIELDS & record.keys(), f"{unit}: invalid static task flow status")
        if record.get("severity") == "info":
            key = owner, rule, file[-3:], point
            require(record.get("check_tree") == {} and remaining.pop(key, None) == message,
                    f"{unit}: unexpected or duplicate static task flow witness")
            witnesses.append((item, spelling))
        else:
            bounds = inventory["actions"].get(owner)
            if file == spec and inventory["function"] and rule in {"UNUSED_VARIABLE", "UNUSED_INITIAL_VALUE"}:
                arg, site = inventory["formals"].get(owner, (None, None))
                prefix = "unused variable" if rule == "UNUSED_VARIABLE" else "unused initial value of"
                advisory = (owner in {inventory["publisher"], inventory["function"]}
                            and point == site and message == f'{prefix} "{arg}"')
            else:
                advisory = (bounds is not None
                            and (bounds[0] <= point <= bounds[1] if file == body else point == declarations[owner])
                            and static_task_advisory(rule, message, file == spec, inventory["action_spellings"][owner]))
            require(advisory and record.get("severity") == "warning",
                    f"{unit}: invalid static task action advisory")
            warnings.append((item, spelling))
        affected.add(owner)
        diagnostics.append(item)
    require(not remaining, f"{unit}: missing static task flow witness")
    require(len(warnings) == len(set(warnings)), f"{unit}: duplicate static task action advisory")
    for record in report["warn_error"]:
        item = diagnostic(record)
        _, file, line, col, _ = item
        require(record == {
                    "rule": "operator-reassociation", "severity": "warning", "how_proved": "trivial",
                    "file": body, "line": line, "col": col,
                    "message": {"text": OPERATOR_REASSOCIATION_ADVISORY_TEXT},
                    "unproved_status": {"status": "unknown"}, "check_tree": {}, "suppressed": "",
                } and file == body and any(first <= (line, col) <= last
                                           for first, last in inventory["actions"].values()),
                f"{unit}: invalid static task reassociation advisory")
        reassociations.append(item)
        diagnostics.append(item)

    expected_claims = {("main", TASK_EFFECTS): set()} if main else {
        (unit, TASK_AORTE): set(), (inventory["singleton"], TASK_AORTE): set()}
    if not main:
        for action in inventory["actions"]:
            expected_claims[action, TASK_AORTE] = set()
            if action not in affected:
                expected_claims[action, TASK_EFFECTS] = set()
        for worker, target in inventory["targets"].items():
            callees = {name for name, _ in inventory["calls"][worker]} if inventory["function"] else {target}
            if worker == inventory["producer"]:
                callees.update(name.lower() for name in external)
            if worker != inventory["computing"]:
                expected_claims[worker, TASK_EFFECTS] = {(name, TASK_EFFECTS) for name in callees}
            expected_claims[worker, TASK_AORTE] = {
                (name, role) for name in callees for role in (TASK_EFFECTS, TASK_AORTE)}

    def reference(item) -> tuple[str, str]:
        require(isinstance(item, dict) and item.keys() == {"arg", "predicate"}
                and item["predicate"] in (TASK_EFFECTS, TASK_AORTE),
                f"{unit}: malformed static task assumption reference")
        return resolve(item["arg"]).lower(), item["predicate"]

    claims = {}
    for item in report["assumptions"]:
        require(item.keys() == {"claim", "assumptions"} and isinstance(item["assumptions"], list),
                f"{unit}: malformed static task claim")
        claim = reference(item["claim"])
        dependencies = [reference(dependency) for dependency in item["assumptions"]]
        require(claim not in claims and len(dependencies) == len(set(dependencies)),
                f"{unit}: duplicate static task claim or dependency")
        claims[claim] = set(dependencies)
    require(claims == expected_claims, f"{unit}: static task claims or dependencies disagree")

    checks = {owner: Counter() for owner in work}
    for record in report["proof"]:
        spelling = resolve(record.get("entity"))
        owner = spelling.lower()
        rule, file, line, col, message = item = diagnostic(record)
        point = (line, col)
        require(record.get("severity") == "info" and record.get("how_proved") == "prover"
                and record.get("unproved_status") == {"status": "unknown"}
                and record.get("check_file") == file
                and all(type(record.get("check_" + key)) is int and record["check_" + key] == value
                        for key, value in (("line", line), ("col", col)))
                and not UNSAFE_RECORD_FIELDS & record.keys(),
                f"{unit}: unproved or misplaced static task check")
        if owner in inventory["targets"]:
            ceiling = re.fullmatch(r'ceiling priority protocol is respected for "([A-Za-z0-9_.]+)"', message)
            valid = (file == spec and point == declarations[owner]
                     and ((rule == TASK_NONTERMINATION and message == "nontermination of task proved")
                          or (rule == TASK_CEILING and ceiling is not None
                              and ceiling[1].lower() == inventory["singleton"])))
            valid |= (owner == inventory["producer"] and file == body
                      and point in inventory["time_sites"].values()
                      and rule == "VC_RANGE_CHECK" and message == "range check proved")
        elif owner == inventory["singleton"]:
            valid = (file == spec and rule in {"VC_RANGE_CHECK", "VC_OVERFLOW_CHECK"}
                     and any(first <= point < after for first, after in inventory["initializers"]))
        else:
            bounds = inventory["actions"].get(owner)
            valid = (bounds is not None and file == body and rule in TASK_SCALAR_CHECKS
                     and bounds[0] <= point <= bounds[1])
        require(valid, f"{unit}: incorrect static task check owner, rule, site or subject")
        checks[owner][rule, file, line, col] += 1
        diagnostics.append(item)
        witnesses.append((item, spelling))
    require(main or checks == work, f"{unit}: static task checks differ from original Why work orders")
    return diagnostics, witnesses, warnings, reassociations, len(covered), len(report["proof"])


def audit_reports(report_dir: Path, expected_units: set[str],
                  trusted_import_units: set[str] | None = None, *,
                  effective_command: list[str] | None = None,
                  application_kind: str | None = None,
                  application_functions: tuple[str, ...] = (),
                  application_procedures: Mapping[str, tuple[str, ...]] | None = None,
                  application_formals: Mapping[str, tuple[tuple[str, str], ...]] | None = None,
                  application_package: Mapping | None = None,
                  application_runtime: Mapping | None = None,
                  indexed_main: bool = False,
                  indexed_packages: bool = False,
                  input_main: Path | None = None,
                  static_task_sources: tuple[Path, Path, Path] | None = None,
                  proof_instance: tuple[int, int, int] | None = None,
                  proof_instances: dict[str, tuple[int, int, int]] | None = None,
                  signed_conversion_instance: tuple[int, int, int] | None = None) -> dict[str, int]:
    """Audit reports against trusted source inventories supplied by the caller.

    ``application_formals`` supplies exact declared names and modes independently
    of reports. It is needed only for the two formal flow-advisory rules; omitting
    it preserves the pre-existing acceptance policy.

    ``application_package`` supplies one original package's name, assigned flag,
    function/procedure/formal inventories, private state names and per-procedure
    transitive writes. All names retain their declaration spelling. This source
    inventory is never reconstructed from report entities or diagnostics.
    A protected package adds its singleton and nested declarations, original
    declaration/body and initialization sites, the point after the closing
    singleton name (``specification_after``), qualified output formal
    locations (owner.formal in ``output_sites``), and syntactic direct package
    callees. The retained direct-call and locking records independently select
    Main's one applicable ceiling witness, including through ordinary wrappers.

    ``application_runtime`` and ``application_package["runtime"]`` supply each
    physical unit's source inventory. ``owner`` lists direct Main operations
    (empty for a package). ``procedures`` maps exact procedure names in
    declaration order to tuples of their direct operation names. ``may_output``
    lists transitive syntactic printers. ``io_loaded`` records whether this
    unit withs Silver_IO or Silver_Arguments, whose spec itself withs Silver_IO.

    ``input_main`` selects a bounded-input Main and its nine runtime files.
    Supply the original admitted Main snapshot in its proof workspace. The
    caller binds that workspace to the report directory and effective argv.

    ``static_task_sources`` selects the separate static-task application audit.
    It supplies (Main, specification, body) paths to the exact admitted physical
    source snapshots in the proof job, including the private `pkg_unit` alias
    when used. The caller must bind those snapshots and the proof directory to
    the job. This audit reads the task topology independently of reports. It
    checks both indexed application units and the four selected runtime units,
    including the application ALIs, Why work orders and report/SARIF agreement.
    """
    require(bool(expected_units), "no implementation units selected for auditing")
    task_inventory = None
    task_unit = None
    task_work = {}
    task_ali_version = None
    input_context = None
    if input_main is not None:
        require(static_task_sources is None and application_kind is None and not application_functions
                and application_procedures is None and application_formals is None
                and application_package is None and application_runtime is None and not indexed_packages
                and proof_instance is None and not proof_instances and signed_conversion_instance is None
                and expected_units == {"main"} | SELECTED_RUNTIME_PACKAGES.keys() | INPUT_PACKAGES.keys()
                and trusted_import_units == {"silver_output_libc", "silver_input_libc", "silver_runtime"},
                "input: conflicting policy or wrong unit inventory")
        input_context = input_inventory(input_main, report_dir)
        indexed_main = True
        application_kind = "assigned"
        application_runtime = dict(owner=("Put_Line",) if input_context["output"] else (),
                                   procedures={}, may_output=(), io_loaded=True)
    if static_task_sources is not None:
        require(application_kind is None and not application_functions
                and application_procedures is None and application_formals is None
                and application_package is None and application_runtime is None
                and proof_instance is None and not proof_instances and signed_conversion_instance is None,
                "static tasks: conflicting application or compiler policy")
        task_inventory = static_task_inventory(static_task_sources)
        task_unit = task_inventory["package"]
        require(task_unit != "main" and task_unit not in SELECTED_RUNTIME_PACKAGES
                and expected_units == {"main", task_unit} | SELECTED_RUNTIME_PACKAGES.keys()
                and trusted_import_units == {"silver_output_libc", "silver_runtime"},
                "static tasks: unexpected application or selected runtime units")
        indexed_main = True
        application_kind = "static"
        task_ali_version = static_task_ali(report_dir, task_inventory)
        task_work = static_task_work(report_dir, task_inventory)
    require(not indexed_main or "main" in expected_units,
            "indexed Main audit requires Main")
    main_inventory = application_inventory("main", application_functions,
                                           application_procedures, application_formals)
    package_unit = None
    package_inventory = None
    protected = None
    package_states: tuple[str, ...] = ()
    package_writes: Mapping[str, tuple[str, ...]] = {}
    package_assigned = False
    if application_package is not None:
        require(application_kind is not None and isinstance(application_package, Mapping),
                "application package inventory requires an application policy")
        package_name = application_package.get("name")
        identifier = r"[A-Za-z]([A-Za-z0-9]|_[A-Za-z0-9])*"
        require(isinstance(package_name, str) and len(package_name) <= 4096
                and re.fullmatch(identifier, package_name) is not None,
                "application: invalid package name")
        package_unit = package_name.lower()
        require(package_unit not in {"main", "silver_io", "silver_arguments", "silver_runtime", "silver_output_libc"}
                and {"main", package_unit} <= expected_units,
                "application: missing or conflicting selected package unit")
        package_inventory = application_inventory(
            package_unit, application_package.get("functions"),
            application_package.get("procedures"), application_package.get("formals"),
            complete_formals=True)
        if "protected" in application_package:
            require(application_runtime is not None and application_package.get("runtime") is not None,
                    "application: protected audit needs direct runtime inventories")
            protected = protected_inventory(package_name, package_inventory, main_inventory,
                                            application_package["protected"])
        require(len(package_inventory["callable_names"]) <= 4096 // 32
                and sum(map(len, package_inventory["source_formals"].values())) <= 4096 // 7,
                "application: package routine inventory exceeds shared source bound")
        package_states = application_package.get("states")
        package_writes = application_package.get("writes")
        package_assigned = application_package.get("assigned")
        require(type(package_assigned) is bool and isinstance(package_states, tuple)
                and len(package_states) + (len(protected["states"]) if protected else 0) <= 4096 // 7
                and all(isinstance(name, str) and len(name) <= 4096
                        and re.fullmatch(identifier, name) is not None for name in package_states)
                and len({name.lower() for name in package_states}) == len(package_states),
                "application: invalid private state inventory")
        require(isinstance(package_writes, Mapping)
                and package_writes.keys() == package_inventory["procedures"].keys()
                and all(isinstance(written, tuple) and set(written) <= set(package_states)
                        and len(set(written)) == len(written) for written in package_writes.values()),
                "application: invalid package write effects")
    require(not indexed_packages or application_package is not None or task_inventory is not None,
            "indexed package reports require a source package inventory")
    # One selected package shares the fresh workspace with Main and the fixed
    # runtime. The project maps its logical unit to this physical source stem.
    package_stem = package_unit
    if indexed_packages and package_unit is not None and len(package_unit) > 64:
        package_stem = "pkg_unit"
    source_stems = {unit: package_stem if unit == package_unit else
                    task_inventory["stem"] if unit == task_unit else unit for unit in expected_units}
    report_names = {unit: (f"{source_stems[unit]}~1.spark" if (indexed_main and unit == "main")
                           or (indexed_packages and unit == package_unit) or unit == task_unit else f"{unit}.spark")
                    for unit in expected_units}
    require({path.name for path in report_dir.glob("*.spark")} == set(report_names.values()),
            "missing report or unexpected compilation-unit report")
    trusted_import_units = trusted_import_units or set()
    stats = {"units": 0, "entities": 0, "flow_checks": 0, "proof_checks": 0,
             "limitation_notes": 0, "imported_entities": 0,
             "trusted_math_notes": 0, "vendor_spec_entities": 0,
             "array_initialization_advisories": 0, "operator_reassociation_advisories": 0}
    instances = dict(proof_instances or {})
    if proof_instance is not None:
        require(SEQUENCE_UNIT not in instances, "duplicate compiler proof-container instance")
        instances[SEQUENCE_UNIT] = proof_instance
    require(not instances or (instances.keys() <= expected_units
            and instances.keys() <= SEQUENCE_INSTANCES.keys() and application_kind is None),
            "vendor proof premises require the reviewed compiler model")
    vendor_entities = {unit: sequence_entities(instance, unit=unit)
                       for unit, instance in instances.items()}
    if signed_conversion_instance is not None:
        require(SIGNED_CONVERSION_UNIT in instances and application_kind is None,
                "signed-conversion premises require the reviewed compiler model")
        vendor_entities[SIGNED_CONVERSION_UNIT].update(
            signed_conversion_entities(signed_conversion_instance))
    require(application_kind in (None, "static", "argument", "assigned", "selected"),
            "unknown application report policy")
    if application_kind is not None and expected_units & SELECTED_RUNTIME_PACKAGES.keys():
        require(SELECTED_RUNTIME_PACKAGES.keys() <= expected_units,
                "application: incomplete selected runtime report set")
    require((not application_functions and not application_procedures and not application_formals
             and application_runtime is None)
            or application_kind is not None,
            "application subprogram inventory requires an application policy")
    main_runtime = application_runtime_inventory(
        application_runtime, main_inventory, argument=application_kind in ("argument", "selected"),
        package=False)
    package_runtime = (application_runtime_inventory(
        application_package.get("runtime"), package_inventory, argument=False, package=True)
        if package_inventory is not None else None)
    all_callable_names = main_inventory["callable_names"] | (
        package_inventory["callable_names"] if package_inventory is not None else set())
    ceiling_required, ali_version = (protected_call_evidence(
        report_dir, package_unit, package_stem, protected, main_inventory, main_runtime, package_runtime)
        if protected else (False, None))
    if input_context:
        ali_version = input_context["version"]
        main_runtime["owner"].add("Read_Line")
    if task_inventory is not None:
        ali_version = task_ali_version
    has_callables = bool(all_callable_names) or application_package is not None or task_inventory is not None
    application_files = {"main.adb"} | ({package_stem + ".ads", package_stem + ".adb"}
                                      if package_unit is not None else set())
    if task_inventory is not None:
        application_files.update((task_inventory["stem"] + ".ads", task_inventory["stem"] + ".adb"))
    if application_kind is not None:
        require("main" in expected_units, "application audit requires Main")
        stats["assignment_advisories"] = 0
        stats["image_advisories"] = 0
        stats["termination_checks"] = 0
        stats["initialization_checks"] = 0
    reports = {unit: read_json(report_dir / name, unique=task_inventory is not None or input_context is not None)
               for unit, name in report_names.items()}
    owned_names: set[str] = set()
    owned_locations: dict[str, set[str]] = {}
    diagnostics: Counter = Counter()
    required_witnesses: Counter = Counter()
    assignment_diagnostics: Counter = Counter()
    task_advisory_owners: Counter = Counter()
    math_diagnostics: Counter = Counter()
    image_diagnostics: Counter = Counter()
    array_initialization_diagnostics: Counter = Counter()
    operator_reassociation_diagnostics: Counter = Counter()
    summary = (report_dir / "gnatprove.out").read_text()
    summaries_by_report = coverage_summaries(summary)
    summary_units = {Path(name).stem: unit for unit, name in report_names.items()}
    require(summaries_by_report.keys() == summary_units.keys(),
            "coverage summary has missing or unexpected units")
    summaries = {summary_units[name]: counts for name, counts in summaries_by_report.items()}
    for unit, report in reports.items():
        if task_inventory is not None and unit in ("main", task_unit):
            continue
        for key, entity in report.get("entities", {}).items():
            if any(Path(location["file"]).stem == source_stems[unit] for location in entity.get("sloc", [])):
                owned_names.add(entity["name"])
                owned_locations.setdefault(entity["name"], set()).update(
                    Path(location["file"]).name for location in entity["sloc"])
    for unit in sorted(expected_units):
        report = reports[unit]
        if task_inventory is not None and unit in ("main", task_unit):
            checks, witnesses, warnings, reassociations, entity_count, proof_count = audit_static_task_report(
                unit, report, summaries[unit], task_inventory, task_work)
            diagnostics.update(checks)
            required_witnesses.update(witnesses)
            task_advisory_owners.update(warnings)
            assignment_diagnostics.update(check for check, _ in warnings)
            operator_reassociation_diagnostics.update(reassociations)
            stats["units"] += 1
            stats["entities"] += entity_count
            stats["proof_checks"] += proof_count
            stats["flow_checks"] += len(report["flow"]) - len(warnings)
            stats["termination_checks"] += sum(item[0] == "SUBPROGRAM_TERMINATION" for item, _ in witnesses)
            stats["initialization_checks"] += sum(item[0] == "UNINITIALIZED" for item, _ in witnesses)
            stats["assignment_advisories"] += len(warnings)
            stats["operator_reassociation_advisories"] += len(reassociations)
            continue
        source_stem = source_stems[unit]
        require(report.get("progress") == "PROGRESS_PROOF", f"{unit}: proof phase incomplete")
        require(report.get("stop_reason") == "STOP_REASON_NONE", f"{unit}: analysis stopped early")
        entities = report.get("entities")
        coverage = report.get("spark")
        require(isinstance(entities, dict) and bool(entities), f"{unit}: no analyzed entities")
        require(isinstance(coverage, dict) and bool(coverage), f"{unit}: no SPARK coverage")
        package_report = package_inventory is not None and unit == package_unit
        application = application_kind is not None and (unit == "main" or package_report)
        if input_context and unit == "main":
            audit_input_main(report_dir, report, input_context)
        if ((application_kind is not None and unit in SELECTED_RUNTIME_PACKAGES)
                or (input_context and unit in INPUT_PACKAGES)):
            required_witnesses.update(audit_selected_runtime(unit, report))
        unit_kind = ("assigned" if package_assigned else "static") if package_report else application_kind
        assignment = application and unit_kind in ("assigned", "selected")
        comparison = application
        if application:
            inventory = package_inventory if package_report else main_inventory
            runtime = package_runtime if package_report else main_runtime
            function_names = inventory["function_names"]
            procedures = inventory["procedures"]
            procedure_outputs = inventory["procedure_outputs"]
            procedure_names = inventory["procedure_names"]
            callable_names = inventory["callable_names"]
            source_formals = inventory["source_formals"]
            callable_spelling = inventory["spelling"]
            declaration_file = source_stem + (".ads" if package_report else ".adb")
            implementation_file = source_stem + ".adb"
            root_name = package_unit if package_report else "main"
            main_entities = {key: value for key, value in entities.items()
                             if value.get("name", "").lower() == root_name}
            local_entities = {key: value for key, value in entities.items()
                              if value.get("name", "").lower() in function_names}
            procedure_entities = {key: value for key, value in entities.items()
                                  if value.get("name", "").lower() in procedure_names}
            require(len(procedure_entities) == len(procedure_names)
                    and {item.get("name", "").lower() for item in procedure_entities.values()} == procedure_names,
                    "application: missing or duplicate source procedure entity")
            object_entities = {key: value for key, value in entities.items()
                               if protected and package_report and value.get("name", "").lower() == protected["prefix"]}
            require(len(object_entities) == int(bool(protected and package_report)),
                    "application: missing or duplicate protected object")
            application_entities = main_entities | local_entities | procedure_entities | object_entities
            require(len(local_entities) == len(function_names)
                    and {item.get("name", "").lower() for item in local_entities.values()} == function_names,
                    "application: missing or duplicate source function entity")
            imported_package_entities = ({key: value for key, value in entities.items()
                if value.get("name", "").lower() in package_inventory["callable_names"]}
                if package_inventory is not None and not package_report else {})
            require(len(imported_package_entities) == len({item.get("name", "").lower()
                    for item in imported_package_entities.values()}),
                    "application: duplicate package dependency")
            ceiling_count = 0
            termination_entities: set[str] = set()
            initialization_entities: set[tuple[str, str]] = set()
            expected_initializations = {(key, output) for key, value in procedure_entities.items()
                                        for output in procedure_outputs[value["name"].lower()]}
            callees = {APPLICATION_OPERATIONS[op]: ("silver_io.ads" if op in OUTPUT_OPERATIONS
                                                    else "silver_arguments.ads")
                       for op in runtime["unit"]}
            if input_context:
                callees[READ_LINE] = "silver_io-input.ads"
            actual_names = [value.get("name") for key, value in entities.items()
                            if key not in application_entities and key not in imported_package_entities]
            procedure_callees = {APPLICATION_OPERATIONS[op]
                                 for calls in runtime["direct"].values() for op in calls}
            required_main = {APPLICATION_OPERATIONS[op]
                             for op in runtime["owner"] & {"First_Or_Default", "Reject"}}
            require(len(main_entities) == 1 and set(actual_names) <= callees.keys()
                    and len(actual_names) == len(set(actual_names))
                    and coverage.keys() == application_entities.keys()
                    and all(value == "all" for value in coverage.values()),
                    "application: unexpected entities or application coverage")
            main_key, main = next(iter(main_entities.items()))
            for key, item in entities.items():
                filename = (declaration_file if key in application_entities
                            else package_stem + ".ads" if key in imported_package_entities
                            else callees[item["name"]])
                require(isinstance(item.get("sloc"), list) and len(item["sloc"]) == 1
                        and all(location.get("file") == filename
                                and type(location.get("line")) is int and location["line"] > 0
                                and type(location.get("column")) is int and location["column"] > 0
                                for location in item["sloc"]),
                        "application: unexpected entity declaration")
                if protected and item["name"].lower() in protected["declarations"]:
                    where = item["sloc"][0]
                    require((where["line"], where["column"]) == protected["declarations"][item["name"].lower()],
                            "application: incorrect original declaration location")
            require(isinstance(report.get("flow"), list), "application: missing flow diagnostics")
            if package_report:
                require(isinstance(report.get("warn_error"), list)
                        and all(isinstance(item, dict) and item.get("rule") in
                                ("operator-reassociation", "imprecise-image")
                                for item in report["warn_error"]),
                        "application: unexpected package warning")
            ordinary_procedures = procedure_names - (protected["operations"]["procedure_names"] if protected else set())
            bare_callees = {inventory["spelling"][p] for p in ordinary_procedures
                            if procedure_writes_formal(inventory, p)}
            imported_bare_callees = set()
            global_output_messages = set()
            if package_inventory is not None:
                if not package_report:
                    imported_bare_callees = {package_inventory["spelling"][p]
                                             for p in package_inventory["procedure_names"]
                                             if (not protected or p in protected["ordinary"])
                                             and procedure_writes_formal(package_inventory, p)}
                global_output_messages = {
                    f'"{state if package_report else package_unit + "." + state.lower()}" '
                    f'is set by "{callee}" but not used after the call'
                    for callee, states in package_writes.items() for state in states}
        own_entities, imports, vendor = audit_unit_coverage(
            source_stem, entities, coverage, summaries[unit],
            TRUSTED_IMPORT_ENTITIES[unit] if unit in trusted_import_units else set(),
            vendor_entities.get(unit, set()))
        stats["imported_entities"] += imports
        stats["vendor_spec_entities"] += vendor
        for key in ("skip_flow_proof", "skip_proof", "pragma_assume"):
            require(report.get(key) == [], f"{unit}: missing or nonempty {key}")
        assumptions = report.get("assumptions")
        require(isinstance(assumptions, list), f"{unit}: missing assumption dependencies")
        main_dependencies = set()
        for entry in assumptions:
            require(isinstance(entry, dict) and isinstance(entry.get("assumptions"), list),
                    f"{unit}: malformed assumption dependencies")
            claim_owner = None
            call_predicates: dict[str, set[str]] = {}
            for index, reference in enumerate([entry.get("claim", {}), *entry["assumptions"]]):
                require(isinstance(reference, dict), f"{unit}: malformed assumption reference")
                require(reference.get("predicate") in {"CLAIM_POST", "CLAIM_AORTE", "CLAIM_EFFECTS"},
                        f"{unit}: unknown assumption predicate")
                if application:
                    require(type(reference.get("arg")) is int and reference["arg"] > 0,
                            "application: dependency references must be positive integer entity identifiers")
                entity = entities.get(f" {reference.get('arg')}", entities.get(str(reference.get("arg"))))
                require(isinstance(entity, dict), f"{unit}: assumption references unknown entity")
                name = entity.get("name")
                if application:
                    if index == 0:
                        claim_owner = name.lower()
                        require(claim_owner == root_name or claim_owner in inventory["callable_names"]
                                or (protected and package_report and claim_owner == protected["prefix"]),
                                "application: claim must belong to the original unit")
                    else:
                        require(entry["claim"]["predicate"] != "CLAIM_EFFECTS"
                                or reference["predicate"] == "CLAIM_EFFECTS",
                                "application: an effects claim requires effects assumptions")
                        if protected:
                            call_free = protected["operations"]["callable_names"] | {protected["prefix"]}
                            require(claim_owner not in call_free,
                                    "application: protected declaration has a subprogram dependency")
                            if name.lower() in protected["ordinary"] | protected["operations"]["callable_names"]:
                                require(name.lower() in protected["calls"].get(claim_owner, ()),
                                        "application: package assumption outside original calls")
                            if name.lower() in protected["operations"]["callable_names"]:
                                require(claim_owner == "main" or (package_report and claim_owner in
                                        inventory["procedure_names"] - call_free),
                                        "application: protected operation outside its caller scope")
                            require(name.lower() not in {root_name, protected["prefix"]},
                                    "application: unit root or protected singleton used as a callee")
                            predicates = call_predicates.setdefault(name, set())
                            require(reference["predicate"] not in predicates,
                                    f"{unit}: duplicate assumption for {name}")
                            predicates.add(reference["predicate"])
                        if name in callees:
                            if claim_owner == "main" and not package_report:
                                permitted = runtime["owner"]
                                main_dependencies.add(name)
                            elif claim_owner in inventory["procedure_names"]:
                                permitted = runtime["direct"][inventory["spelling"][claim_owner]]
                            else:
                                permitted = ()
                            require(name.rsplit(".", 1)[1] in permitted,
                                    "application: runtime dependency outside its claim owner's direct operations")
                if application and reference["predicate"] == "CLAIM_POST":
                    require(name in CONTRACTED_RUNTIME_OPERATIONS or (input_context and name == READ_LINE),
                            "application: subprogram has an unapproved claim")
                locations = entity.get("sloc", [])
                trusted_runtime = name in TRUSTED_RUNTIME_CALLEES and bool(locations) and all(
                    Path(location["file"]).name == TRUSTED_RUNTIME_CALLEES[name]
                    for location in locations)
                owned_dependency = name in owned_names and bool(locations) and all(
                    Path(location["file"]).name in owned_locations[name] for location in locations)
                trusted_math = bool(instances) and big_integer_callee(entity)
                require(application or owned_dependency or trusted_runtime or trusted_math,
                        f"{unit}: unapproved external assumption dependency {name}")
            # Register_Assumptions_For_Call contributes a set per retained
            # target to this claim. A folded-away call can contribute nothing.
            for target, predicates in call_predicates.items():
                expected = {"CLAIM_EFFECTS"}
                if entry["claim"]["predicate"] == "CLAIM_AORTE":
                    expected.add("CLAIM_AORTE")
                    if target in CONTRACTED_RUNTIME_OPERATIONS:
                        expected.add("CLAIM_POST")
                require(predicates == expected, f"{unit}: incomplete assumptions for {target}")
        if application:
            require((required_main <= main_dependencies if main_dependencies
                     else set(actual_names) <= procedure_callees),
                    "application: unexpected entities or missing Main runtime dependencies")
        for key in ("flow", "proof", "warn_error"):
            records = report.get(key)
            require(isinstance(records, list), f"{unit}: missing {key} results")
            for record in records:
                require(isinstance(record, dict), f"{unit}: malformed {key} record")
                reassociation_note = (record.get("rule") == "operator-reassociation"
                                      or (isinstance(record.get("message"), dict)
                                          and record["message"].get("text") == OPERATOR_REASSOCIATION_ADVISORY_TEXT))
                if reassociation_note:
                    require(key == "warn_error"
                            and set(record) == {"rule", "severity", "how_proved", "file", "line", "col",
                                                "message", "unproved_status", "check_tree", "suppressed"}
                            and record.get("rule") == "operator-reassociation"
                            and record.get("severity") == "warning"
                            and record.get("how_proved") == "trivial"
                            and isinstance(record.get("file"), str)
                            and ((application and record.get("file") == source_stem + ".adb")
                                 or (application_kind is None
                                     and record.get("file") in OPERATOR_REASSOCIATION_SOURCES.get(unit, set())))
                            and type(record.get("line")) is int and record["line"] > 0
                            and type(record.get("col")) is int and record["col"] > 0
                            and record.get("message") == {"text": OPERATOR_REASSOCIATION_ADVISORY_TEXT}
                            and record.get("unproved_status") == {"status": "unknown"}
                            and record.get("check_tree") == {}
                            and record.get("suppressed") == "",
                            f"{unit}: unexpected operator-reassociation advisory")
                    stats["operator_reassociation_advisories"] += 1
                array_note = (record.get("rule") == "array-initialization"
                              or (isinstance(record.get("message"), dict)
                                  and record["message"].get("text") == ARRAY_INITIALIZATION_ADVISORY_TEXT))
                if array_note:
                    require(((application_kind is None and unit in ARRAY_INITIALIZATION_UNITS) or application)
                            and key == "warn_error"
                            and set(record) == {"rule", "severity", "how_proved", "file", "line", "col",
                                                "message", "unproved_status", "check_tree", "suppressed"}
                            and record.get("rule") == "array-initialization"
                            and record.get("severity") == "warning"
                            and record.get("how_proved") == "trivial"
                            and record.get("file") == source_stem + ".adb"
                            and type(record.get("line")) is int and record["line"] > 0
                            and type(record.get("col")) is int and record["col"] > 0
                            and record.get("message") == {"text": ARRAY_INITIALIZATION_ADVISORY_TEXT}
                            and record.get("unproved_status") == {"status": "unknown"}
                            and record.get("check_tree") == {}
                            and record.get("suppressed") == "",
                            f"{unit}: unexpected array-initialization advisory")
                    stats["array_initialization_advisories"] += 1
                image_note = (application and key == "warn_error"
                              and not array_note and not reassociation_note)
                if image_note:
                    require(record.get("severity") == "warning"
                            and record.get("how_proved") == "trivial"
                            and record.get("rule") == "imprecise-image"
                            and record.get("file") == implementation_file
                            and type(record.get("line")) is int and record["line"] > 0
                            and type(record.get("col")) is int and record["col"] > 0
                            and isinstance(record.get("message"), dict)
                            and record["message"].get("text") in IMAGE_ADVISORY_TEXTS
                            and isinstance(record.get("unproved_status"), dict)
                            and record["unproved_status"].get("status") == "unknown"
                            and record.get("check_tree") == {}
                            and record.get("suppressed") == ""
                            and not any(field in record for field in
                                        ("entity", "justification", "justified", "annot_kind", "justif_msg")),
                            "application: unexpected Image advisory")
                    stats["image_advisories"] += 1
                termination = (application and key == "flow"
                               and record.get("rule") == "SUBPROGRAM_TERMINATION")
                if termination:
                    entity_key = f" {record.get('entity')}"
                    if entity_key not in entities:
                        entity_key = str(record.get("entity"))
                    local = local_entities.get(entity_key)
                    require(local is not None and entity_key not in termination_entities
                            and record.get("severity") == "info"
                            and record.get("how_proved") == "flow"
                            and record.get("file") == declaration_file
                            and type(record.get("line")) is int and record["line"] > 0
                            and type(record.get("col")) is int and record["col"] > 0
                            and type(record.get("entity")) is int and record["entity"] > 0
                            and record.get("message") == {"text":
                                f'implicit aspect Always_Terminates on "{callable_spelling[local["name"].lower()]}" '
                                "has been proved, subprogram will terminate"}
                            and not any(field in record for field in
                                        ("justification", "justified", "suppressed", "annot_kind", "justif_msg")),
                            "application: unexpected function termination record")
                    if protected:
                        require((record["line"], record["col"]) == protected["declarations"][local["name"].lower()],
                                "application: incorrect termination witness location")
                    termination_entities.add(entity_key)
                    stats["termination_checks"] += 1
                initialization = (application and key == "flow"
                                  and record.get("rule") == "UNINITIALIZED")
                if initialization:
                    entity_key = f" {record.get('entity')}"
                    if entity_key not in entities:
                        entity_key = str(record.get("entity"))
                    procedure = procedure_entities.get(entity_key)
                    outputs = (() if procedure is None else procedure_outputs[procedure["name"].lower()])
                    matching = [output for output in outputs
                                if record.get("message") == {"text": f'initialization of "{output}" proved'}]
                    require(procedure is not None and len(matching) == 1
                            and (entity_key, matching[0]) not in initialization_entities
                            and record.get("severity") == "info"
                            and record.get("how_proved") == "flow"
                            and record.get("file") == declaration_file
                            and type(record.get("line")) is int and record["line"] > 0
                            and type(record.get("col")) is int and record["col"] > 0
                            and type(record.get("entity")) is int and record["entity"] > 0
                            and not any(field in record for field in
                                        ("justification", "justified", "suppressed", "annot_kind", "justif_msg")),
                            "application: unexpected procedure output initialization record")
                    if protected:
                        formal = procedure["name"].lower() + "." + matching[0].lower()
                        require((record["line"], record["col"]) == protected["output_sites"][formal],
                                "application: incorrect initialization witness location")
                    initialization_entities.add((entity_key, matching[0]))
                    stats["initialization_checks"] += 1
                advisory = application and key == "flow" and not termination and not initialization
                if advisory:
                    owner = entities.get(f" {record.get('entity')}", entities.get(str(record.get("entity")), {}))
                    owner_name = owner.get("name", "").lower()
                    message = record.get("message", {}).get("text", "")
                    unused_match = re.fullmatch(r'"([^"]+)" is set by "([^"]+)" but not used after the call', message)
                    unused_call = False
                    if unused_match is not None:
                        target, callee = unused_match.groups()
                        protected_body = bool(protected and owner_name in protected["operations"]["callable_names"])
                        protected_copyback = bool(protected and any(
                            target_name in protected["operations"]["procedure_names"]
                            and protected["operations"]["spelling"][target_name] == callee
                            and procedure_writes_formal(protected["operations"], target_name)
                            for target_name in protected["calls"].get(owner_name, ())))
                        local_call = not protected_body and eligible_procedure_call(owner_name, callee, inventory, package=package_report)
                        imported_call = not protected_body and eligible_procedure_call(owner_name, callee, inventory,
                                                                package=package_report, imported=True)
                        writable = (protected_copyback or callee in bare_callees and local_call
                                    or callee in imported_bare_callees and imported_call)
                        reader_write = (input_context is not None and callee == "Read_Line"
                                        and owner_name == "main"
                                        and ((record.get("line"), record.get("col")), target)
                                        in input_context["writes"])
                        unused_call = (reader_write or (message in global_output_messages
                                        and (local_call if package_report else imported_call))
                            or (writable and len(target) <= 4096
                                and re.fullmatch(r"[A-Za-z](?:[A-Za-z0-9]|_[A-Za-z0-9])*", target) is not None)
                            or not protected_body and runtime_output_target(target, callee, owner_name, inventory, runtime,
                                package=package_report, imported_runtime=None if package_report else package_runtime))
                    no_effect = (record.get("rule") == "INEFFECTIVE" and owner_name in procedure_names
                                 and message == f'subprogram "{callable_spelling[owner_name]}" has no effect')
                    inout_only_read = (record.get("rule") == "INOUT_ONLY_READ"
                        and owner_name in procedure_names
                        and any(mode == "in out" and record.get("message") == {
                            "text": f'"{name}" is not modified, could be IN'}
                            for name, mode in source_formals.get(owner_name, ())))
                    unused_initial_value = (record.get("rule") == "UNUSED_INITIAL_VALUE"
                        and any(mode in ("in", "in out") and record.get("message") == {
                            "text": f'unused initial value of "{name}"'}
                            for name, mode in source_formals.get(owner_name, ())))
                    require(owner_name != (protected["prefix"] if protected else None)
                            and record.get("severity") == "warning"
                            and record.get("how_proved") == "flow"
                            and record.get("file") == (declaration_file if no_effect or record.get("rule") in
                                {"UNUSED_VARIABLE", "INOUT_ONLY_READ", "UNUSED_INITIAL_VALUE"}
                                else implementation_file)
                            and type(record.get("line")) is int and record["line"] > 0
                            and type(record.get("col")) is int and record["col"] > 0
                            and type(record.get("entity")) is int and record["entity"] > 0
                            and entities.get(f" {record['entity']}", entities.get(str(record["entity"]))) in application_entities.values()
                            and (no_effect or inout_only_read or unused_initial_value
                                 or (record.get("rule") == "UNUSED_VARIABLE"
                                  and entities.get(f" {record['entity']}", entities.get(str(record["entity"]))) in (local_entities | procedure_entities).values()
                                  and re.fullmatch(r'unused variable "[A-Za-z]([A-Za-z0-9]|_[A-Za-z0-9])*"',
                                                   record.get("message", {}).get("text", "")) is not None)
                                 or (record.get("rule") == "INEFFECTIVE"
                                  and (re.fullmatch(r'initialization of "[A-Za-z]([A-Za-z0-9]|_[A-Za-z0-9])*" has no effect',
                                                    record.get("message", {}).get("text", "")) is not None
                                       or unused_call
                                       or (assignment and record.get("message", {}).get("text") == "unused assignment")
                                       or (comparison and record.get("message", {}).get("text") == "statement has no effect")))
                                 or (comparison and record.get("rule") == "DEAD_CODE"
                                     and record.get("message", {}).get("text") == "this statement is never reached")),
                            "assignment: unexpected flow diagnostic")
                    limit = (len('"" is set by "" but not used after the call') + 2 * 4096 + 1 if unused_call
                             else len('initialization of "" has no effect') + 4096)
                    require(len(record["message"]["text"]) <= limit,
                            "assignment: advisory names exceed source bound")
                    require(not any(field in record for field in
                                    ("justification", "justified", "suppressed", "annot_kind", "justif_msg")),
                            "assignment: suppressed or justified diagnostic")
                    stats["assignment_advisories"] += 1
                if application and key == "proof":
                    owner = entities.get(f" {record.get('entity')}", entities.get(str(record.get("entity")), {}))
                    owner_name = owner.get("name", "").lower()
                    point = (record.get("line"), record.get("col"))
                    ceiling = record.get("rule") == "VC_CEILING_PRIORITY_PROTOCOL"
                    if ceiling:
                        require(ceiling_required and not package_report and owner_name == "main"
                                and point == protected["declarations"]["main"]
                                and record.get("unproved_status") == {"status": "unknown"}
                                and isinstance(record.get("message"), dict)
                                and record["message"].keys() == {"text"}
                                and isinstance(record["message"]["text"], str)
                                and (ceiling_name := re.fullmatch(
                                    r'ceiling priority protocol is respected for "([A-Za-z0-9_.]+)"',
                                    record["message"]["text"]))
                                and ceiling_name[1].lower() == protected["prefix"],
                                "application: unexpected protected ceiling witness")
                        ceiling_count += 1
                    if protected and package_report:
                        require(all(type(value) is int and value > 0 for value in point),
                                "application: invalid package check location")
                        if record.get("file") == implementation_file:
                            for operation, (first, after) in protected["bodies"].items():
                                require(not first <= point < after or owner_name == operation,
                                        "application: wrong protected operation owner")
                        if (record.get("file") == declaration_file
                                and protected["declarations"][protected["prefix"]] <= point < protected["specification_after"]):
                            require(owner_name == protected["prefix"],
                                    "application: wrong protected declaration owner")
                    if protected and owner_name == protected["prefix"]:
                        require(package_report and record.get("file") == declaration_file
                                and point in protected["integer_initializer_sites"]
                                and record.get("rule") in {"VC_RANGE_CHECK", "VC_OVERFLOW_CHECK"},
                                "application: invalid protected component initialization check")
                    if protected and owner_name in protected["operations"]["callable_names"]:
                        require(package_report and record.get("file") == implementation_file
                                and all(type(value) is int for value in point)
                                and protected["bodies"][owner_name][0] <= point < protected["bodies"][owner_name][1]
                                and record.get("rule") in {"VC_RANGE_CHECK", "VC_OVERFLOW_CHECK", "VC_DIVISION_CHECK"},
                                "application: invalid protected operation check")
                    require(record.get("severity") == "info" and record.get("how_proved") == "prover"
                            and (ceiling or record.get("rule") in {"VC_RANGE_CHECK", "VC_LENGTH_CHECK", "VC_OVERFLOW_CHECK", "VC_DIVISION_CHECK", "VC_INDEX_CHECK"})
                            and record.get("file") in ({implementation_file, declaration_file}
                                                       if package_report else {implementation_file})
                            and type(record.get("line")) is int and record["line"] > 0
                            and type(record.get("col")) is int and record["col"] > 0
                            and type(record.get("entity")) is int and record["entity"] > 0
                            and entities.get(f" {record['entity']}", entities.get(str(record["entity"]))) in application_entities.values(),
                            "application: expected a proved application range, length, overflow, division or index check")
                    require(not any(field in record for field in
                                    ("justification", "justified", "suppressed", "annot_kind", "justif_msg")),
                            "application: suppressed or justified safety check")
                limitation = (key == "warn_error" and record.get("rule") in PROOF_LIMITATION_NOTES
                              and record.get("severity") == "warning")
                math_note = (bool(instances) and key == "warn_error"
                             and record.get("severity") == "warning"
                             and record.get("how_proved") == "trivial"
                             and record.get("unproved_status") == {"status": "unknown"}
                             and big_integer_validity(record.get("rule"), record.get("file"),
                                                      record.get("line"), record.get("col"),
                                                      record.get("message")))
                require(record.get("message", {}).get("text") != BIG_INTEGER_VALIDITY_TEXT or math_note,
                        "vendor math note: unreviewed premise classification")
                require(record.get("severity") == "info" or limitation or advisory or math_note or image_note or array_note or reassociation_note,
                        f"{unit}: {key} diagnostic is not proved/info: {record}")
                if limitation:
                    stats["limitation_notes"] += 1
                if math_note:
                    stats["trusted_math_notes"] += 1
                require(record.get("how_proved") in ("flow", "prover", "trivial"),
                        f"{unit}: justified or unproved {key} result: {record}")
                require(not record.get("justification") and not record.get("justified"),
                        f"{unit}: justified result")
                require(("suppressed" not in record or ((limitation or image_note or array_note or reassociation_note) and record["suppressed"] == ""))
                        and not record.get("annot_kind") and not record.get("justif_msg"),
                        f"{unit}: suppressed result")
                require(isinstance(record.get("rule"), str) and isinstance(record.get("file"), str)
                        and isinstance(record.get("line"), int) and isinstance(record.get("col"), int),
                        f"{unit}: incomplete diagnostic location/rule")
                if key in ("flow", "proof"):
                    require(f" {record.get('entity')}" in entities or str(record.get("entity")) in entities,
                            f"{unit}: diagnostic references unknown entity")
                diagnostic = (record["rule"], Path(record["file"]).name, record["line"], record["col"],
                              record.get("message", {}).get("text"))
                # Package snapshots may use a short physical stem. Each required
                # witness still names its full Ada owner, including ordinary calls.
                if application and (package_inventory is not None or input_context) and (
                        key == "proof" or termination or initialization):
                    witness = entities.get(f" {record['entity']}", entities.get(str(record["entity"])))
                    required_witnesses[(diagnostic, witness["name"])] += 1
                diagnostics[diagnostic] += 1
                if advisory:
                    assignment_diagnostics[diagnostic] += 1
                if math_note:
                    math_diagnostics[diagnostic] += 1
                if image_note:
                    image_diagnostics[diagnostic] += 1
                if array_note:
                    array_initialization_diagnostics[diagnostic] += 1
                if reassociation_note:
                    operator_reassociation_diagnostics[diagnostic] += 1
        if application:
            require(ceiling_count == int(ceiling_required and not package_report),
                    "application: missing or duplicate protected ceiling witness")
            require(termination_entities == local_entities.keys(),
                    "application: missing source function termination coverage")
            require(initialization_entities == expected_initializations,
                    "application: missing source procedure output initialization coverage")
        stats["units"] += 1
        stats["entities"] += len(own_entities)
        stats["flow_checks"] += (len(termination_entities) + len(initialization_entities)) if application else len(report["flow"])
        stats["proof_checks"] += len(report["proof"])

    sarif = read_json(report_dir / "gnatprove.sarif", unique=task_inventory is not None or input_context is not None)
    require(sarif.get("version") == "2.1.0", "unsupported SARIF schema")
    runs = sarif.get("runs")
    require(isinstance(runs, list) and len(runs) == 1, "missing or ambiguous GNATprove invocation")
    run = runs[0]
    version = run.get("tool", {}).get("driver", {}).get("version", "")
    require(re.match(r"FSF 16\.1\.\d+\b", version) is not None, "unexpected GNATprove version family")
    if ali_version is not None:
        require(version.split()[1] == ali_version, "application: protected ALI and SARIF versions disagree")
    invocations = run.get("invocations")
    require(isinstance(invocations, list) and len(invocations) == 1, "missing GNATprove execution status")
    invocation = invocations[0]
    require(invocation.get("executionSuccessful") is True and invocation.get("exitCode") == 0,
            "GNATprove invocation failed")
    command_line = invocation.get("commandLine", "")
    require(isinstance(command_line, str), "missing GNATprove command line")
    if effective_command is not None:
        # GNATprove 16.1 records argv joined by spaces, without shell quoting.
        # Its lossy string cannot recover boundaries in paths containing spaces
        # or quotes. Full audits use the actual captured argv and check this
        # producer representation exactly before inspecting the options.
        require(command_line == " ".join(effective_command),
                "recorded GNATprove invocation differs from the effective command")
        arguments = effective_command
    else:
        # Standalone report audits have no captured argv. Inspect literal
        # producer tokens conservatively; do not interpret quotes as shell code.
        arguments = command_line.split()
    require("--mode=all" in arguments and "--report=all" in arguments,
            "GNATprove did not record full flow/proof analysis and reporting")
    # A later repeated switch wins in GNATprove; membership alone is insufficient.
    for option, expected in (("--mode", "all"), ("--report", "all")):
        values = [argument.split("=", 1)[1] for argument in arguments if argument.startswith(option + "=")]
        require(values == [expected], f"conflicting/repeated {option} configuration")
    require(not has_callables or "--no-inlining" in arguments,
            "application: subprogram proofs require modular no-inlining analysis")
    if task_inventory is not None or input_context:
        require("-U" in arguments and "--no-loop-unrolling" in arguments
                and [arg for arg in arguments if arg.startswith("--checks-as-errors=")] == ["--checks-as-errors=on"],
                "application: expected full-unit modular proof configuration")
    results = run.get("results")
    require(isinstance(results, list), "missing SARIF results")
    sarif_diagnostics: Counter = Counter()
    required_witness_sites = {diagnostic for diagnostic, _ in required_witnesses}
    sarif_required_witnesses: Counter = Counter()
    task_advisory_sites = {diagnostic for diagnostic, _ in task_advisory_owners}
    sarif_task_advisory_owners: Counter = Counter()
    for result in results:
        reassociation_note = (result.get("ruleId") == "operator-reassociation"
                              or (isinstance(result.get("message"), dict)
                                  and result["message"].get("text") == OPERATOR_REASSOCIATION_ADVISORY_TEXT))
        if reassociation_note:
            # Compare before extracting locations so missing/malformed nested
            # fields fail closed as well. Multiset equality below retains every
            # occurrence, including a spec warning repeated by an importing unit.
            require(any(result == {
                        "ruleId": "operator-reassociation", "kind": "open", "level": "warning",
                        "message": {"text": OPERATOR_REASSOCIATION_ADVISORY_TEXT},
                        "locations": [{"physicalLocation": {
                            "artifactLocation": {"uri": diagnostic[1]},
                            "region": {"startLine": diagnostic[2], "startColumn": diagnostic[3]}}}],
                        "suppressions": [{"kind": "external"}]}
                        for diagnostic in operator_reassociation_diagnostics),
                    "SARIF must preserve the exact operator-reassociation advisory classification")
        locations = result.get("locations", [])
        require(len(locations) == 1, "missing/ambiguous SARIF diagnostic location")
        location = locations[0]["physicalLocation"]
        region = location["region"]
        diagnostic = (result.get("ruleId"), Path(location["artifactLocation"]["uri"]).name,
                      region["startLine"], region["startColumn"],
                      result.get("message", {}).get("text"))
        if diagnostic in required_witness_sites:
            # The mandatory witnesses carry their SPARK owner at the original
            # source site. GNATprove emits that owner as one SARIF logical location.
            logical = locations[0].get("logicalLocations")
            owner = (logical[0].get("name") if isinstance(logical, list) and len(logical) == 1
                     and isinstance(logical[0], dict) else None)
            require(isinstance(owner, str) and logical == [{"name": owner}]
                    and (diagnostic, owner) in required_witnesses
                    and location["artifactLocation"]["uri"] == diagnostic[1]
                    and type(region["startLine"]) is int and type(region["startColumn"]) is int
                    and result.get("kind") == "pass" and result.get("level") == "none",
                    "SARIF must preserve the required runtime postcondition owner or application owner, "
                    "physical filename, location and proof classification")
            sarif_required_witnesses[(diagnostic, owner)] += 1
        if reassociation_note:
            require(type(region["startLine"]) is int and type(region["startColumn"]) is int,
                    "SARIF operator-reassociation locations must be integers")
        advisory = (diagnostic in assignment_diagnostics
                    and location["artifactLocation"]["uri"] == diagnostic[1]
                    and diagnostic[1] in application_files
                    and result.get("kind") == "open" and result.get("level") == "warning")
        require(diagnostic not in assignment_diagnostics or advisory,
                "assignment: SARIF must preserve unused-value advisory classification")
        if diagnostic in task_advisory_sites:
            logical = locations[0].get("logicalLocations")
            owner = (logical[0].get("name") if isinstance(logical, list) and len(logical) == 1
                     and isinstance(logical[0], dict) else None)
            require(isinstance(owner, str) and logical == [{"name": owner}]
                    and (diagnostic, owner) in task_advisory_owners
                    and type(region["startLine"]) is int and type(region["startColumn"]) is int,
                    "static tasks: incorrect SARIF action advisory owner or location")
            sarif_task_advisory_owners[diagnostic, owner] += 1
        limitation = (result.get("ruleId") in PROOF_LIMITATION_NOTES
                      and result.get("kind") in ("open", "informational")
                      and result.get("level") == "warning")
        math_note = (diagnostic in math_diagnostics
                     and result.get("kind") == "open" and result.get("level") == "warning"
                     and big_integer_validity(result.get("ruleId"), location["artifactLocation"]["uri"],
                                              region["startLine"], region["startColumn"],
                                              result.get("message")))
        require(diagnostic not in math_diagnostics or math_note,
                "vendor math note: SARIF must preserve the exact premise classification")
        image_note = (diagnostic in image_diagnostics
                      and location["artifactLocation"]["uri"] == diagnostic[1]
                      and result.get("kind") == "open" and result.get("level") == "warning")
        require(diagnostic not in image_diagnostics or image_note,
                "application: SARIF must preserve the exact Image advisory classification")
        array_note = diagnostic in array_initialization_diagnostics
        if array_note:
            require(type(region["startLine"]) is int and region["startLine"] > 0
                    and type(region["startColumn"]) is int and region["startColumn"] > 0
                    and result == {
                        "ruleId": "array-initialization", "kind": "open", "level": "warning",
                        "message": {"text": ARRAY_INITIALIZATION_ADVISORY_TEXT},
                        "locations": [{"physicalLocation": {
                            "artifactLocation": {"uri": diagnostic[1]},
                            "region": {"startLine": diagnostic[2], "startColumn": diagnostic[3]}}}],
                        "suppressions": [{"kind": "external"}]},
                    "SARIF must preserve the exact array-initialization advisory classification")
        require((result.get("ruleId") != "array-initialization"
                 and result.get("message", {}).get("text") != ARRAY_INITIALIZATION_ADVISORY_TEXT) or array_note,
                "unreviewed SARIF array-initialization advisory")
        require(result.get("kind") in ("pass", "informational") or limitation or advisory or math_note or image_note or array_note or reassociation_note,
                f"SARIF result not proved: {result}")
        require(result.get("level", "none") in ("none", "note") or limitation or advisory or math_note or image_note or array_note or reassociation_note,
                f"SARIF warning/error: {result}")
        # GNATprove marks its disabled-by-default limitation diagnostics as
        # externally suppressed, as it does the pedantic reassociation advisory.
        # These producer markers are not obligation suppressions.
        suppressions = result.get("suppressions", [])
        require((not image_note and not suppressions)
                or ((limitation or image_note or array_note or reassociation_note) and suppressions == [{"kind": "external"}]),
                "suppressed SARIF diagnostic")
        sarif_diagnostics[diagnostic] += 1
    require(required_witnesses == sarif_required_witnesses,
            "SARIF and SPARK required runtime postcondition or package witness multiplicities disagree")
    require(task_advisory_owners == sarif_task_advisory_owners,
            "static tasks: SARIF and SPARK action advisories disagree")
    require(diagnostics == sarif_diagnostics, "SARIF and SPARK diagnostic coverage disagree")
    total_rows = re.findall(r"(?m)^Total\s+.*$", summary)
    require(len(total_rows) == 1, "missing/ambiguous proof totals in coverage summary")
    totals = re.sub(r"\([^)]*\)", "", total_rows[0]).split()[1:]
    require(len(totals) == 5, "unsupported coverage summary totals")
    counts = [0 if value == "." else int(value) for value in totals]
    require(counts == [stats["flow_checks"] + stats["proof_checks"], stats["flow_checks"],
                       stats["proof_checks"], 0, 0], "coverage summary and SPARK check totals disagree")
    return stats


def audit_sources(source_dir: Path, report_dir: Path,
                  generated_dir: Path | None = None, *,
                  effective_command: list[str] | None = None) -> dict[str, int]:
    require(source_dir.is_dir(), f"missing source directory: {source_dir}")
    sources = sorted(path for path in source_dir.rglob("*") if path.suffix in (".ads", ".adb"))
    if generated_dir is not None:
        require((generated_dir / "silver_build.ads").is_file(),
                f"missing platform configuration: {generated_dir / 'silver_build.ads'}")
        binding = generated_dir / "silver_library_sources.ads"
        require(binding.is_file(), f"missing runtime source binding: {binding}")
        require(binding.read_bytes() == runtime_source_configuration(source_dir),
                "embedded runtime source bytes differ from current source; bootstrap and rebuild")
        if (source_dir / "silver_image_adapter.adb").is_file():
            require((generated_dir / "silver_image_config.ads").is_file(),
                    "missing original Image vendor binding; bootstrap and rebuild")
        sources.extend(sorted(path for path in generated_dir.rglob("*")
                              if path.suffix in (".ads", ".adb")))
    for source in sources:
        audit_source_policy(source)
        if source.name in TRUSTED_IMPORT_SPECS:
            audit_import_spec(source)
    expected_units = {path.stem for path in sources}
    trusted_units = {path.stem for path in sources if path.name in TRUSTED_IMPORT_SPECS}
    proof_instances = {unit: audit_sequence_instance(source_dir / (unit + ".ads"))
                       for unit in SEQUENCE_INSTANCES if source_dir / (unit + ".ads") in sources}
    conversion_source = source_dir / (SIGNED_CONVERSION_UNIT + ".ads")
    conversion_instance = (audit_signed_conversion_instance(conversion_source)
                           if conversion_source in sources else None)
    stats = audit_reports(report_dir, expected_units, trusted_units,
                          effective_command=effective_command, proof_instances=proof_instances,
                          signed_conversion_instance=conversion_instance)
    for source in sources:
        report = report_dir / f"{source.stem}.spark"
        require(report.stat().st_mtime_ns >= source.stat().st_mtime_ns,
                f"{source}: proof evidence predates source; rerun GNATprove")
    return stats


def audit_source_policy(source: Path) -> None:
    # Ignore strings, character literals, comments and layout when recognizing
    # directives. Report-level checks remain necessary for skipped/justified
    # obligations; source checks also reject directives that could prevent a
    # check from being generated in the first place.
    tokens = [piece if piece.startswith('"') else piece.lower() for piece in source_tokens(source)]
    forbidden = {"assume", "suppress", "suppress_all", "assertion_policy", "check_policy",
                 "check", "annotate", "warnings"}
    # Caller-local Hide_Info removes these expression bodies from the proof
    # context; it supplies no facts and leaves every obligation required.
    hide_info_forms = {
        ("pragma", "annotate", "(", "gnatprove", ",", "hide_info", ",",
         '"Expression_Function_Body"', ",", target, ")", ";")
        for target in ("raw_list_spec", "list_spec", "initializer_message",
                       "raw_initializer_message", "procedure_output_message",
                       "raw_procedure_output_message", "termination_policy",
                       "initialization_policy", "initialization_index_model",
                       "raw_initialization_index", "diagnostic_message",
                       "reader_policy", "raw_reader_policy",
                       "report_policy", "raw_report_policy",
                       "map_name", "raw_map_name",
                       "raw_diagnostic_message", "output_message", "raw_output_message",
                       "formal_advisory_message", "raw_formal_advisory_message",
                       "object_policy", "raw_object_policy",
                       "dependencies_spec", "raw_dependencies_spec")}
    # Audit_Normalized_Report repeats these guards with identical arguments in
    # Object_Policy. Hide their bodies, not the guards or their obligations.
    metadata_hide_info_forms = {
        ("pragma", "annotate", "(", "gnatprove", ",", "hide_info", ",",
         '"Expression_Function_Body"', ",", "application_metadata", ".", target, ")", ";")
        for target in ("valid", "owned_views_match")}
    for index, (left, right) in enumerate(zip(tokens, tokens[1:])):
        hide_info = (source.name == "silver_library_reports.adb"
                     and (tuple(tokens[index:index + 12]) in hide_info_forms
                          or tuple(tokens[index:index + 14]) in metadata_hide_info_forms))
        require(left != "pragma" or right not in forbidden or hide_info,
                f"{source}: forbidden assumption/check-policy pragma {right}")
    for index, token in enumerate(tokens):
        if token == "spark_mode":
            require(tokens[index:index + 4] != ["spark_mode", "=", ">", "off"]
                    and tokens[index:index + 3] != ["spark_mode", "(", "off"],
                    f"{source}: SPARK_Mode Off is outside the compiler policy")


def audit_import_spec(source: Path) -> None:
    require(not source.with_suffix(".adb").exists(), f"{source}: trusted import has an implementation body")
    # Preserve quoted external symbol names exactly, including whitespace and
    # doubled quotes. Only layout/comments outside strings are irrelevant.
    tokens = "".join(source_tokens(source)).encode("ascii")
    actual = hashlib.sha256(tokens).hexdigest()
    require(actual == TRUSTED_IMPORT_SPECS.get(source.name),
            f"{source}: imported symbols/contracts changed; review the declared external trust boundary")


def main() -> None:
    host = native_layout(ROOT)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, default=ROOT / "src")
    parser.add_argument("--generated-dir", type=Path, default=host.generated)
    parser.add_argument("--report-dir", type=Path, default=host.compiler / "obj/gnatprove")
    args = parser.parse_args()
    if __package__:
        from .proof_provenance import validate_provenance
    else:
        from proof_provenance import validate_provenance
    require(args.source_dir.resolve() == (host.root / "src").resolve()
            and args.generated_dir.resolve() == host.generated.resolve(),
            "audited source directories must match the native proof provenance")
    manifest = validate_provenance(host, args.report_dir)
    stats = audit_sources(args.source_dir, args.report_dir, args.generated_dir,
                          effective_command=manifest["command"])
    print("Complete GNATprove evidence: " + ", ".join(f"{count} {name}" for name, count in stats.items()))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"proof evidence rejected: {error}", file=sys.stderr)
        raise SystemExit(1)
