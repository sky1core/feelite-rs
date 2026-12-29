# SPDX-License-Identifier: Apache-2.0
import json
from pathlib import Path
import sys

FINAL = {
    ("decimalModulo_holds",): ("Feelite", "DecimalModuloFinalStatementTypes", "decimalModulo"),
    ("decimalModuloCohort_holds",): ("Feelite", "DecimalModuloFinalStatementTypes", "decimalModuloCohort"),
}
PREMISES = ("Feelite", "DecimalModuloPremises", "premisesJointlySatisfiable")
AXIOMS = {
    ("propext",),
    ("Classical", "choice"),
    ("Quot", "sound"),
    ("feelite_decnum", "core", "num", "U64", "carrying_mul_add"),
    ("feelite_decnum", "core", "slice", "Slice", "first_mut"),
    ("feelite_decnum", "core", "iter", "traits", "iterator", "Iterator", "cmp", "default"),
    ("feelite_decnum", "core", "slice", "iter", "Iter", "Insts", "CoreIterTraitsIteratorIteratorSharedAT", "rposition"),
    ("feelite_decnum", "core", "num", "U64", "borrowing_sub"),
    ("feelite_decnum", "core", "num", "U64", "carrying_add"),
    ("feelite_decnum", "core", "num", "U64", "trailing_zeros"),
    ("feelite_decnum", "I64", "Insts", "CoreConvertTryFromI128TryFromIntError", "try_from"),
    ("feelite_decnum", "U64", "Insts", "CoreConvertTryFromI128TryFromIntError", "try_from"),
    ("feelite_decnum", "core", "num", "U64", "bit_width"),
}


def fail(message):
    raise SystemExit(f"Modulo export check: {message}")


def show(name):
    return ".".join(map(str, name))


def main():
    export, lean_commit, config = Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3])
    names = {0: ()}
    constants = {}
    declarations = {}
    axioms = []
    with export.open() as lines:
        meta = json.loads(next(lines))["meta"]
        if meta["lean"]["githash"] != lean_commit:
            fail("export was not made by the pinned Lean")
        for line in lines:
            record = json.loads(line)
            if "in" in record:
                if "str" in record:
                    part, component, expected = record["str"], record["str"]["str"], str
                else:
                    part, component, expected = record["num"], record["num"]["i"], int
                if type(component) is not expected:
                    fail(f"name record {record['in']} has a component of the wrong kind")
                names[record["in"]] = names[part["pre"]] + (component,)
            elif "ie" in record:
                if "const" in record:
                    constants[record["ie"]] = record["const"]
            elif "il" not in record:
                (kind, body), = record.items()
                if kind == "inductive":
                    continue
                name = names[body["name"]]
                if name in declarations:
                    fail(f"{show(name)} is exported twice")
                declarations[name] = (kind, body)
                if kind == "axiom":
                    axioms.append(name)
    for theorem, statement in FINAL.items():
        kind, body = declarations.get(theorem, (None, None))
        if kind != "thm" or body["levelParams"]:
            fail(f"{show(theorem)} is not an exported theorem without universe parameters")
        stated = constants.get(body["type"])
        if stated is None or names[stated["name"]] != statement or stated["us"]:
            fail(f"{show(theorem)} does not state {show(statement)}")
        if declarations.get(statement, (None,))[0] != "def":
            fail(f"{show(statement)} is not an exported definition")
    kind, body = declarations.get(PREMISES, (None, None))
    if kind != "thm" or body["levelParams"]:
        fail(f"{show(PREMISES)} is not an exported theorem without universe parameters")
    if set(axioms) != AXIOMS or len(axioms) != len(AXIOMS):
        fail(f"exported axioms {sorted(map(show, axioms))} differ from {sorted(map(show, AXIOMS))}")
    config.write_text(json.dumps({
        "export_file_path": str(export),
        "use_stdin": False,
        "permitted_axioms": sorted(map(show, AXIOMS)),
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "pp_to_stdout": True,
        "print_success_message": True,
    }, indent=2) + "\n")
    print(f"Modulo export: both theorems state their pinned statements; {len(axioms)} axioms as expected")


if __name__ == "__main__":
    main()
