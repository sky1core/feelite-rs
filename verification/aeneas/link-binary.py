# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import re
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, declarations, rewritten, statement
from prepare_bindings import check_comparison_kernel

source, budget, operand, output = map(Path, sys.argv[1:])
here = regenerated_models(__file__)
text = source.read_text()
if "sorry" in text or "native_decide" in text:
    raise ValueError("Incomplete binary translation")
raw = declarations(text)
state = declarations(budget.read_text())
values = declarations(operand.read_text())
domain = declarations(source_path(here, "NumberDomainProbe.lean").read_text())
driver = declarations(source_path(here, "RoundedPowerDriverCallees.lean").read_text())

names = {}
for name in state.keys() & raw.keys():
    expected = statement(state[name])
    if name == "outcome.RuntimeFailure":
        expected = f"axiom {name} : Type"
    if name == "eval.state.Evaluation.spend_data":
        expected = f"axiom {name} : " + arrow_type(name, expected)
    if name != "value.Value" and statement(raw[name]).split() != expected.split():
        raise ValueError(f"Budget declaration differs: {name}")
    names[name] = "PowerBudgetExtract." + name

for name in ("alloc.rcs.arc.Arc", "value.Entry", "value.ValueLayout", "value.CollectionBacking",
             "value.Collection", "value.FunctionValue", "number.Number", "value.Value",
             "value.Value.as_number", "syntax.ast.Op", "syntax.ast.Op.text"):
    if statement(raw[name]) != statement(values[name]):
        raise ValueError(f"Operand declaration differs: {name}")
    names[name] = "OperandCall." + name

for name in ("feelite_decnum.DecimalScale", "feelite_decnum.fixed_division.CompactDivisionKind",
             "feelite_decnum.rounded_power.PowerPrecision", "eval.numeric.PowerRequest",
             "eval.numeric.PowerStage", "eval.numeric.Arithmetic"):
    if statement(raw[name]) != statement(domain[name]):
        raise ValueError(f"Different numeric type: {name}")
    names[name] = "feelite." + name

for name in ("core.num.Usize.saturating_mul", "Usize.Insts.CoreConvertTryFromU128TryFromIntError.try_from",
             "eval.wide_work_units"):
    if statement(raw[name]) != statement(driver[name]):
        raise ValueError(f"Driver declaration differs: {name}")
    names[name] = "feelite." + name

for name in ("eval.failure.EvaluationFailure", "eval.numeric.PowerOperands",
             "eval.numeric.finish_integer_power", "eval.numeric.prepare_power",
             "eval.numeric.arithmetic", "eval.numeric.division_kind", "eval.failure.type_error",
             "eval.numeric.PowerOperands.stage_bound", "feelite_decnum.rounded_power.PowerPrecision.doubled"):
    if statement(raw[name]).split()[:3] != ["axiom", name, ":"]:
        raise ValueError(f"Expected external dependency: {name}")
    declaration = (values if name == "eval.failure.type_error" else
                   driver if name.endswith(("stage_bound", "doubled")) else domain)
    target = name.removeprefix("feelite_decnum.") if name.endswith(".doubled") else name
    link = statement(declaration[target])
    if not link.startswith(("def ", "structure ", "inductive ")) or "sorry" in link:
        raise ValueError(f"Missing binary callee: {name}")
    names[name] = "feelite." + name
names["eval.failure.type_error"] = "OperandCall.eval.failure.type_error"
names["eval.numeric.finish_integer_power"] = "feelite.LinkedPower.eval.numeric.finish_integer_power"
initial = "feelite_decnum.rounded_power.PowerPrecision.INITIAL"
if " ".join(statement(raw[initial]).split()) != (
        "axiom " + initial + " : Result feelite_decnum.rounded_power.PowerPrecision"):
    raise ValueError("Unexpected initial precision")
names[initial] = "(ok feelite." + initial + ")"

for name in ("value.Value", "syntax.ast.Op", "eval.numeric.PowerRequest", "eval.numeric.PowerStage",
             "eval.numeric.Arithmetic", "feelite_decnum.fixed_division.CompactDivisionKind"):
    for case in re.findall(r"^\| (\w+) :", statement(raw[name]), re.M):
        names[name + "." + case] = names[name] + "." + case

for name in ("eval.account_data", "eval.operate_binary_loop.body", "eval.operate_binary_loop",
             "eval.operate_binary"):
    if not statement(raw[name]).startswith("def "):
        raise ValueError(f"Incomplete binary extraction: {name}")


check_comparison_kernel(here, domain)

def ordered():
    folder = source_path(here, "NumericOrder")
    templates = (folder / "FunsExternal.lean").read_text()
    external = declarations(templates)
    control = declarations((folder / "Types.lean").read_text())
    for current in (declarations((folder / "Funs.lean").read_text()), external):
        if control.keys() & current.keys():
            raise ValueError("Duplicate ordering declaration")
        control.update(current)

    arc = "_root_.alloc.rcs.arc.Arc"
    counts = {key: block.count(arc) for key, block in control.items() if arc in block}
    if counts != {"value.Collection": 1, "value.Value": 1,
                  "eval.builtin_collection_equal.scalar_order": 1, "eval.Ordered.new": 2}:
        raise ValueError(f"Unexpected standalone ordering Arc references: {counts}")
    for key in counts:
        control[key] = control[key].replace(arc, "alloc.rcs.arc.Arc")

    failure = "eval.failure.EvaluationFailure.Insts.CoreConvertFromRuntimeFailure"
    for key in ("diagnostic.Span", "value.CollectionBacking", "value.Collection",
                "value.FunctionValue", "value.Value", "eval.OrderedComparison", "syntax.ast.Op",
                "syntax.ast.Op.text", "core.str.Str.len", "alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref",
                "eval.failure.type_error", failure + ".from", failure, "eval.data_units"):
        if statement(control[key]).split() != statement(raw[key]).split():
            raise ValueError(f"Ordering declaration differs: {key}")

    key = "eval.eval_ordering"
    for name, caller, body in ((key, raw, control), ("eval.account_data", external, raw),
                               ("eval.failure.type_error", raw, values)):
        ty = arrow_type(name, statement(body[name]))
        if statement(caller[name]).split() != f"axiom {name} : {ty}".split():
            raise ValueError(f"Ordering call signature differs: {name}")
    compare = "number.Number.compare"
    if arrow_type(compare, statement(domain[compare])) != "number.Number → number.Number → Result Std.I8":
        raise ValueError("Unexpected numeric comparison signature")
    names[compare] = "feelite." + compare

    string_cmp = "Str.Insts.CoreCmpOrd.cmp"
    if statement(external[string_cmp]).split() != f"axiom {string_cmp} : Str → Str → Result Ordering".split():
        raise ValueError("Unexpected string comparison signature")
    cases = ("eval.Ordered", string_cmp, "comparison.compare_strings",
             "core.cmp.Ordering.is_lt", "core.cmp.Ordering.is_gt",
             "core.cmp.Ordering.is_le", "core.cmp.Ordering.is_ge",
             "eval.Ordered.compare", "eval.Ordered.new", key)
    if set(cases) & raw.keys() != {key}:
        raise ValueError("Ambiguous ordering link")
    for name in cases[2:]:
        if not statement(control[name]).startswith(f"def {name}"):
            raise ValueError(f"Expected ordering body: {name}")
    fixed = "instance orderingDiscriminant : Discriminant Ordering Std.I8 where"
    if templates.count(fixed) != 1:
        raise ValueError("Missing ordering discriminant")
    tag = templates[templates.index(fixed):].split("\n\n")[0]
    return key, {name: control[name] for name in cases}, "local " + tag


ordering, definitions, tags = ordered()
linked_raw = {}
for key, block in raw.items():
    if key == ordering:
        linked_raw.update(definitions)
    else:
        linked_raw[key] = block

identifier = re.compile(r"\b[A-Za-z_]\w*(?:\.\w+)+\b")
header = text.split("/--", 1)[0].replace("module\npublic import Aeneas\n@[expose] public section",
                                       "import OperationBudgetProbe\nimport LinkedPowerCalls")
blocks = [header.rstrip(), tags]
for name, block in linked_raw.items():
    if name in names:
        continue
    code = statement(block)
    linked = identifier.sub(lambda m: names.get(m[0], m[0]), code)
    if code.split(chr(34))[1::2] != linked.split(chr(34))[1::2]:
        raise ValueError(f"Literal changed in {name}")
    blocks.append(rewritten(block, code, linked))
blocks.append("end BinaryExtract")
output.write_text("\n\n".join(blocks) + "\n")
