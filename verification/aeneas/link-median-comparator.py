# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, copied, declarations, statement

source, output, prepared, sort_output = map(Path, sys.argv[1:])
probe = declarations(source.read_text())
domain = declarations(source_path(regenerated_models(__file__), "NumberDomainProbe.lean").read_text())
order = "feelite_decnum.fixed_compare.exact_decimal_order"
sort = "eval.builtin_aggregate.aggregate_sort.sort"
closure = sort + ".closure"
[call] = [name for name in probe if name.startswith(closure + ".") and name.endswith(".call_mut")]
for name in ("feelite_decnum.Uint256", "feelite_decnum.fixed_exact.normalized.FixedExactDecimal",
             "number.render_segments.DigitDomain", "number.Number", "number.Repr", "number.NarrowNumber",
             "number.NarrowFlags", "number.WideNumber", "number.Number.exact_operand_ref",
             "number.Number.compare"):
    if statement(probe[name]) != statement(domain[name]):
        raise ValueError(f"Median comparison differs from NumberDomainProbe: {name}")

operand = "feelite_decnum.fixed_exact.normalized.ExactDecimalRef"
if statement(probe[operand]) != f"axiom {operand} : Type" or not statement(domain[operand]).startswith(
        f"structure {operand} where"):
    raise ValueError("Different fixed comparison operand in NumberDomainProbe")
signature = arrow_type(order, statement(domain[order]))
if " ".join(statement(probe[order]).split()) != f"axiom {order} : {signature}":
    raise ValueError("Different fixed comparison signature in NumberDomainProbe")
if not statement(probe[sort]).endswith("  sorry"):
    raise ValueError("Recheck the aggregate sort extraction")
if not statement(probe[call]).startswith("def") or "sorry" in probe[call]:
    raise ValueError("Missing comparator body")

output.write_text("\n".join([
    "import NormalizeReference.NumberDomainProbe", "",
    "open Aeneas Aeneas.Std Result", "", "set_option linter.unusedVariables false", "",
    "noncomputable section", "", "namespace feelite", "",
    f"example : {signature} := {order}", "", probe[closure], "", probe[call], "", "end feelite", ""
]))

prepared = prepared.read_text()
generic = declarations(prepared)
if generic.keys() != probe.keys() or any(generic[k] != probe[k] for k in probe if k != sort):
    raise ValueError("Preparing the sort call changed its comparator or another declaration")
if not statement(generic[sort]).startswith("def") or "sorry" in generic[sort]:
    raise ValueError("Missing parametric sort wrapper")
compare = call.removesuffix(".call_mut")
ops = [k for k in generic if k.startswith(closure + ".") and k != call]
if len(ops) != 3 or compare not in ops or any("sorry" in generic[k] for k in ops):
    raise ValueError("Incomplete sort comparator instance")
def operation(key):
    code = statement(generic[key])
    if key.endswith(".call_once"):
        if code.count("(c :") != 1:
            raise ValueError("Unexpected comparator receiver")
        code = code.replace("(c :", "(_c :")
    return copied(prepared, key, code)


sort_output.write_text("\n\n".join([
    "import MedianComparator", "open Aeneas Aeneas.Std Result", "noncomputable section", "namespace feelite",
    *(operation(k) for k in ["alloc.slice.Slice.sort_by", *ops, sort]),
    f"def {sort}_numbers (values : Slice number.Number) :=\n  {sort}\n    {compare}\n    values ()",
    "end feelite"]) + "\n")
