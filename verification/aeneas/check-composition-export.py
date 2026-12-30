# SPDX-License-Identifier: Apache-2.0
import json
from pathlib import Path
import re
import sys

FIELDS = ("absent", "conclusions", "kinds", "premises", "statements", "targets")
KINDS = ("axiom", "def", "inductive", "thm")


def unique_keys(pairs):
    keys = [key for key, _ in pairs]
    if len(set(keys)) != len(keys):
        raise SystemExit(f"Duplicate obligation keys: {sorted({key for key in keys if keys.count(key) > 1})}")
    return dict(pairs)


def exact_keys(value, expected, field):
    if not isinstance(value, dict):
        raise SystemExit(f"Obligation {field} must be an object")
    if value.keys() != set(expected):
        raise SystemExit(f"Obligation {field} has unknown keys {sorted(value.keys() - set(expected))} "
                         f"and lacks {sorted(set(expected) - value.keys())}")


def single_name(value, field):
    if not isinstance(value, str):
        raise SystemExit(f"Obligation {field} must be a name")
    return value


def name_list(value, field):
    if not isinstance(value, list) or not all(isinstance(item, str) for item in value):
        raise SystemExit(f"Obligation {field} must be a list of names")
    if len(set(value)) != len(value):
        raise SystemExit(f"Duplicate name in obligation {field}")
    return value


def name_table(value, field, entry):
    if not isinstance(value, dict):
        raise SystemExit(f"Obligation {field} must map theorem names")
    return {key: entry(item, f"{field} of {key}") for key, item in value.items()}


def read_obligations(path):
    data = json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique_keys)
    exact_keys(data, FIELDS, "file")
    exact_keys(data["kinds"], KINDS, "kinds")
    obligations = {
        "targets": frozenset(name_list(data["targets"], "targets")),
        "statements": name_table(data["statements"], "statements", single_name),
        "premises": name_table(data["premises"], "premises", name_list),
        "conclusions": name_table(data["conclusions"], "conclusions", name_list),
        "kinds": {kind: name_list(data["kinds"][kind], kind) for kind in KINDS},
        "absent": name_list(data["absent"], "absent"),
    }
    listed = [item for kind in KINDS for item in obligations["kinds"][kind]] + obligations["absent"]
    if len(set(listed)) != len(listed):
        raise SystemExit("A name is listed under two kinds")
    if obligations["conclusions"] and obligations["conclusions"].keys() != obligations["targets"]:
        raise SystemExit("Conclusion obligations must cover every target or none")
    return obligations


def read_axiom_report(path, targets):
    text = Path(path).read_text(encoding="utf-8")
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\[\]]*)\]", text)
    reports.extend((theorem, "") for theorem in re.findall(r"'([^']+)' does not depend on any axioms", text))
    if len(reports) != len(targets) or {theorem for theorem, _ in reports} != targets:
        raise SystemExit("Unexpected composition theorem axiom reports")
    allowed = {axiom.strip() for _, axioms in reports for axiom in axioms.split(",") if axiom.strip()}
    if allowed.intersection({"sorryAx", "Lean.ofReduceBool"}):
        raise SystemExit("Unpermitted trust in composition axiom reports")
    return allowed


def record_conclusion_references(record, references, names, contracts):
    empty = frozenset()
    if "const" in record:
        name = ".".join(map(str, names[record["const"]["name"]]))
        used = frozenset((name,)) if name in contracts else empty
    elif "app" in record:
        app = record["app"]
        used = references.get(app["fn"], empty) | references.get(app["arg"], empty)
    elif "letE" in record:
        let = record["letE"]
        used = references.get(let["value"], empty) | references.get(let["body"], empty)
    elif "forallE" in record:
        used = references.get(record["forallE"]["body"], empty)
    elif "lam" in record:
        used = references.get(record["lam"]["body"], empty)
    elif "proj" in record:
        used = references.get(record["proj"]["struct"], empty)
    else:
        return
    if used:
        references[record["ie"]] = used


def read_export(path, lean_commit, obligations):
    """Read the declared kinds, the leading binders of the theorems with premises, the constant after them
    of the theorems with a fixed statement and the contracts that the conclusions refer to."""
    statements, premises, conclusions = obligations["statements"], obligations["premises"], obligations["conclusions"]
    shaped = statements.keys() | premises.keys()
    defined = {statements[theorem] for theorem in conclusions if theorem in statements}
    contracts = {contract for listed in conclusions.values() for contract in listed}
    names, declarations, constants, binders, references = {0: ()}, {}, {}, {}, {}
    taken, stated, theorem_types, definition_values = {}, {}, {}, {}

    def constant(expression):
        return ".".join(map(str, names[constants[expression]])) if expression in constants else None

    with Path(path).open(encoding="utf-8") as records:
        if json.loads(next(records))["meta"]["lean"]["githash"] != lean_commit:
            raise SystemExit("Composition export is not from the pinned Lean")
        for line in records:
            record = json.loads(line)
            if "in" in record:
                row = record["str"] if "str" in record else record["num"]
                names[record["in"]] = names[row["pre"]] + (row["str"] if "str" in record else row["i"],)
            elif "ie" in record:
                if shaped and "const" in record and not record["const"]["us"]:
                    constants[record["ie"]] = record["const"]["name"]
                elif shaped and "forallE" in record:
                    binders[record["ie"]] = record["forallE"]
                if contracts:
                    record_conclusion_references(record, references, names, contracts)
            elif "il" not in record:
                kind, body = next(iter(record.items()))
                for item in body["types"] if kind == "inductive" else (body,):
                    declared = ".".join(map(str, names[item["name"]]))
                    if declared in declarations:
                        raise SystemExit(f"Duplicate composition export declaration: {declared}")
                    declarations[declared] = kind
                if kind == "thm" and declared in shaped and not body["levelParams"]:
                    expression, leading = body["type"], []
                    for _ in premises.get(declared, ()):
                        binder = binders.get(expression)
                        if binder is None:
                            break
                        leading.append((binder["binderInfo"], constant(binder["type"])))
                        expression = binder["body"]
                    if declared in premises:
                        taken[declared] = leading
                    if declared in statements:
                        stated[declared] = constant(expression)
                if (kind == "thm" and declared in conclusions and declared not in statements and
                        not body["levelParams"]):
                    theorem_types[declared] = body["type"]
                if kind == "def" and declared in defined and not body["levelParams"]:
                    definition_values[declared] = body["value"]
    used = {}
    for theorem in conclusions:
        if theorem in statements:
            conclusion = definition_values.get(statements[theorem])
        else:
            conclusion = theorem_types.get(theorem)
        used[theorem] = references.get(conclusion, frozenset())
    return declarations, taken, stated, used


def check(obligations, allowed, declarations, taken, stated, used):
    missing = obligations["targets"] - {declared for declared, kind in declarations.items() if kind == "thm"}
    if missing:
        raise SystemExit(f"Missing composition theorems: {sorted(missing)}")
    for kind, listed in obligations["kinds"].items():
        for declared in listed:
            if declarations.get(declared) != kind:
                raise SystemExit(f"{declared} must be declared as {kind}")
    for declared in obligations["absent"]:
        if declared in declarations:
            raise SystemExit(f"{declared} must not be declared")
    for theorem, listed in obligations["premises"].items():
        leading = taken.get(theorem, [])
        for position, premise in enumerate(listed):
            if leading[position:position + 1] != [("default", premise)]:
                raise SystemExit(f"{theorem} must take explicit premise {premise}")
    for theorem, statement in obligations["statements"].items():
        if declarations.get(statement) != "def" or stated.get(theorem) != statement:
            raise SystemExit(f"{theorem} must state {statement}")
    for theorem, contracts in obligations["conclusions"].items():
        for contract in contracts:
            if declarations.get(contract) != "def" or contract not in used[theorem]:
                raise SystemExit(f"{theorem} must reference {contract} in its conclusion")
    axioms = {declared for declared, kind in declarations.items() if kind == "axiom"}
    if axioms != allowed:
        raise SystemExit(f"Composition axiom difference: extra={sorted(axioms - allowed)}, missing={sorted(allowed - axioms)}")


def main():
    exported, lean_commit, axiom_report, obligation_file, config = sys.argv[1:]
    obligations = read_obligations(obligation_file)
    allowed = read_axiom_report(axiom_report, obligations["targets"])
    check(obligations, allowed, *read_export(exported, lean_commit, obligations))
    Path(config).write_text(json.dumps({
        "export_file_path": exported,
        "use_stdin": False,
        "permitted_axioms": sorted(allowed),
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "pp_to_stdout": True,
        "print_success_message": True,
    }, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
