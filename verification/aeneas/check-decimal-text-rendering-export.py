# SPDX-License-Identifier: Apache-2.0
import json
from pathlib import Path
import sys

FINAL = {
    ("Feelite", "DecimalTextRenderingProof", f"{name}_holds"): ("Feelite", "DecimalTextRenderingFinalStatementTypes", name)
    for name in ("stored", "full", "byteExact", "representation")
}
FINAL["Feelite", "DecimalTextRenderingPremises", "premisesJointlySatisfiable"] = (
    "Feelite", "DecimalTextRenderingPremises", "JointlySatisfiable"
)
AXIOMS = {
    ("propext",),
    ("Classical", "choice"),
    ("Quot", "sound"),
    ("feelite", "I128", "Insts", "CoreConvertFromU32", "from"),
    ("feelite", "I64", "Insts", "CoreConvertFromU32", "from"),
    ("feelite", "I32", "Insts", "CoreConvertTryFromI64TryFromIntError", "try_from"),
    ("feelite", "alloc", "rcs", "arc", "Arc", "get_mut"),
    ("feelite", "alloc", "rcs", "arc", "Arc", "new"),
    ("feelite", "alloc", "rcs", "arc", "Arc", "Insts", "CoreCloneClone", "clone"),
    ("feelite", "alloc", "rcs", "arc", "Arc", "Insts", "CoreOpsDerefDeref", "deref"),
    ("feelite", "Shared0A", "Insts", "CoreCmpOrd", "cmp"),
    ("feelite", "core", "iter", "traits", "iterator", "Iterator", "cmp", "default"),
    ("feelite", "core", "num", "U64", "bit_width"),
    ("feelite", "core", "num", "U64", "trailing_zeros"),
    ("feelite", "core", "slice", "iter", "Iter", "Insts", "CoreIterTraitsIteratorIteratorSharedAT", "rposition"),
    ("PowerWriter", "feelite_decnum", "core", "slice", "iter", "Iter", "Insts", "CoreIterTraitsIteratorIteratorSharedAT", "rposition"),
    ("feelite", "Usize", "Insts", "CoreConvertTryFromI128TryFromIntError", "try_from"),
    ("feelite", "core", "option", "Option", "and_then"),
    ("feelite", "core", "result", "Result", "ok"),
    ("feelite", "Str", "Insts", "AllocBorrowToOwnedString", "to_owned"),
    ("feelite", "core", "str", "converts", "from_utf8"),
    ("feelite", "core", "str", "error", "Utf8Error"),
    ("feelite", "core", "str", "error", "Utf8Error", "Insts", "CoreFmtDebug", "fmt"),
}


CONSTRUCTION_FINAL = {
    ("Feelite", "NumberConstructionProof", f"{name}_holds"):
        ("Feelite", "NumberConstructionFinalStatementTypes", name)
    for name in ("integers", "fixed", "parsed", "literal", "prefixText", "signs", "outputs", "jointlySatisfiable")
}
CONSTRUCTION_FINAL["Feelite", "NumberInputs", "literalBounds"] = (
    "Feelite", "NumberConstructionSpec", "LiteralBounds"
)
CONSTRUCTION_AXIOMS = AXIOMS | {
    ("feelite", "core", "num", "I64", "abs_diff"),
    ("feelite", "core", "num", "I64", "unsigned_abs"),
    ("feelite", "core", "slice", "iter", "Iter", "Insts", "CoreIterTraitsIteratorIteratorSharedAT", "fold"),
}


def fail(message):
    raise SystemExit(f"Number export check: {message}")


def show(name):
    return ".".join(map(str, name))


def main():
    if sys.argv[1:2] == ["--construction"]:
        label, final, allowed = "Number construction", CONSTRUCTION_FINAL, CONSTRUCTION_AXIOMS
        source, lean_commit, destination = sys.argv[2:]
    else:
        label, final, allowed = "Decimal text rendering", FINAL, AXIOMS
        source, lean_commit, destination = sys.argv[1:]
    export, config = Path(source), Path(destination)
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
    for theorem, statement in final.items():
        kind, body = declarations.get(theorem, (None, None))
        if kind != "thm" or body["levelParams"]:
            fail(f"{show(theorem)} is not an exported theorem without universe parameters")
        stated = constants.get(body["type"])
        if stated is None or names[stated["name"]] != statement or stated["us"]:
            fail(f"{show(theorem)} does not state {show(statement)}")
        if declarations.get(statement, (None,))[0] != "def":
            fail(f"{show(statement)} is not an exported definition")
    if set(axioms) != allowed or len(axioms) != len(allowed):
        fail(f"exported axioms {sorted(map(show, axioms))} differ from {sorted(map(show, allowed))}")
    config.write_text(json.dumps({
        "export_file_path": str(export),
        "use_stdin": False,
        "permitted_axioms": sorted(map(show, allowed)),
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "pp_to_stdout": True,
        "print_success_message": True,
    }, indent=2) + "\n")
    print(f"{label} checked {len(final)} fixed theorem types and {len(axioms)} expected axioms")


if __name__ == "__main__":
    main()
