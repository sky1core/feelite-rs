# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import declarations, opaque_product, statement

source, output = map(Path, sys.argv[1:])
here = regenerated_models(__file__)
core = declarations(source.read_text())
domain = declarations(source_path(here, "NumberDomainProbe.lean").read_text())
mean = declarations(source_path(here, "MeanQuotientCalculate.lean").read_text())
sample = declarations(source_path(here, "SampleRatioProbe.lean").read_text())
division = source_path(here, "DivisionProbe.lean").read_text()

nonzero = ["core.num.niche_types.NonZeroU128Inner", "core.num.nonzero.NonZero"]
shared = ["diagnostic.Span", "eval.failure.EvaluationFailure", "eval.numeric.range_overflow",
          "number.render_segments.DigitDomain", "number.render_segments.PUBLIC_DECIMAL_PLACES",
          "number.render_segments.STORED_DECIMAL_PLACES", "number.decimal_text.classify_digits",
          "feelite_decnum.decimal_limb.Uint256.digits"]
workspace = "feelite_decnum.wide.mean.limb_workspace."
kernel = {"fixed_sqrt.decimal_sqrt", "fixed_sqrt.sample_ratio.sample_ratio"}
limbs = {"fixed_exact.normalized.mul_active", "payload.integer_words", "wide.mean.exponent_gap",
         "wide.mean.limb_workspace.signed_order", "wide.mean.limb_workspace.scale_into"}
linked = {"feelite_decnum." + name for name in kernel | limbs}
failure = "eval.failure.EvaluationFailure"
overflow = "eval.numeric.range_overflow"
if (statement(core[failure]) != f"axiom {failure} : Type" or
        not statement(domain[failure]).startswith(f"inductive {failure} where\n")):
    raise ValueError("Unexpected evaluation failure type")
result = f"Result {failure}"
if (statement(core[overflow]) != f"axiom {overflow}\n  : diagnostic.Span → Str → {result}" or
        not statement(domain[overflow]).startswith(
            f"def {overflow}\n  (span : diagnostic.Span) (operation : Str) :\n  {result}\n  := do\n")):
    raise ValueError("Unexpected range overflow signature")
reverse = "core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator"
enumerate_field = ("  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default\n"
                   f"    ({reverse}\n    traitsdouble_endedDoubleEndedIteratorInst)\n")
if statement(domain[reverse]).count(enumerate_field) != 1:
    raise ValueError("Unexpected reverse iterator instance")
domain_reverse = statement(domain[reverse]).replace(enumerate_field, "")
for name in ((core.keys() & domain.keys()) | set(shared)) - linked - {failure, overflow}:
    if statement(core[name]) != (domain_reverse if name == reverse else statement(domain[name])):
        raise ValueError(f"Core declaration differs from NumberDomainProbe: {name}")
for name, origin in ((nonzero[0], sample), (nonzero[1], mean), ("alloc.vec.Vec.truncate", mean)):
    if statement(core[name]) != statement(origin[name]):
        raise ValueError(f"Core declaration differs from its imported model: {name}")
for name in ["fixed_exact.normalized.FixedExactDecimal", "Uint256", "DecimalScale",
             "wide.mean.limb_workspace.SignedWords", "radix_carry.LimbOp",
             "fixed_sqrt.FixedSqrtError"]:
    body = statement(core["feelite_decnum." + name]).replace("feelite_decnum.", "")
    if division.count("\n" + body + "\n\n") != 1:
        raise ValueError(f"Core type differs from DivisionProbe: {name}")
for name in ["fixed_sqrt.NonnegativeRadicand", "fixed_sqrt.NonnegativeRadicand.without_padding"]:
    body = statement(core["feelite_decnum." + name]).replace("feelite_decnum.", "")
    if body.split() != statement(sample[name]).split():
        raise ValueError(f"Core declaration differs from SampleRatioProbe: {name}")
for name in limbs:
    if not statement(core["feelite_decnum." + name]).startswith("axiom ") or not any(
            line.split()[:2] == ["def", name] for line in division.splitlines()):
        raise ValueError(f"Expected limb body in DivisionProbe: {name}")
for name in kernel:
    if not statement(core["feelite_decnum." + name]).startswith("axiom ") or not statement(
            sample[name]).startswith("def "):
        raise ValueError(f"Expected kernel body in SampleRatioProbe: {name}")

arc = "alloc.rcs.arc.Arc"
if statement(core[arc]) != "axiom alloc.rcs.arc.Arc (T : Type _) : Type":
    raise ValueError("Unexpected Arc declaration")
core[arc] = f"abbrev {arc} := feelite.{arc}"
median = "feelite_decnum.fixed_exact.median."
for name in (
    "eval.builtin_aggregate.median_pair",
    median + "median_positions",
    median + "middle_positions",
    median + "MedianKey.Blanket.from_operand",
    median + "DecimalOrderKey.Insts.Feelite_decnumFixed_exactMedianMedianKey.from_operand",
    median + "DecimalOrderKey.Insts.CoreCmpOrd.cmp",
    *(f"{width}.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.scaled" for width in ("I64", "I128")),
):
    if statement(core[name]).split()[:2] != ["def", name]:
        raise ValueError(f"Expected extracted median body: {name}")

for caller, callee, count in (
    ("eval.builtin_aggregate.median_pair", median + "median_positions", 1),
    (median + "median_positions", median + "middle_positions", 3),
    (median + "middle_positions", "core.slice.Slice.select_nth_unstable", 1),
    (median + "middle_positions", "core.iter.traits.iterator.Iterator.max.default", 1),
):
    body = statement(core[caller]).split(":= do", 1)[1]
    if body.count(callee) != count:
        raise ValueError(f"Unexpected median calls from {caller} to {callee}")

median_iterator = {
    "core.iter.adapters.map.Map.Insts.CoreCloneClone",
    "core.iter.adapters.map.Map.Insts.CoreCloneClone.clone",
    "core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator",
    "core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next",
    "core.iter.traits.iterator.Iterator.map.default",
    "core.iter.traits.iterator.Iterator.max.default",
    "core.slice.Slice.select_nth_unstable",
    "core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq",
}
if not median_iterator <= core.keys():
    raise ValueError("Missing mapped median operand declarations")
copies = median_iterator | {arc, "number.Number", "number.Number.logical_operand", "number.decimal_text.stored_number",
          "eval.numeric.store", "core.result.Result.is_err", "alloc.slice.Slice.sort_by_key",
          "SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter",
          "alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend",
          "core.iter.traits.iterator.Iterator.filter_map.default", "core.slice.Slice.sort_unstable"}
copies.update(workspace + name for name in ("combine_ordered", "multiply_into", "add_into",
                                          "add_magnitudes", "subtract_ordered_magnitudes"))
copied = [name for name in core if name in copies or name.startswith((
        "value.", "eval.builtin_aggregate.", "eval.builtin_transcendental.",
        "feelite_decnum.fixed_exact.median.", "feelite_decnum.fixed_exact.sum.",
        "Pair.Insts.CoreCmp", "I64.Insts.Feelite_decnumFixed_exactSumSignedCoefficient",
        "I128.Insts.Feelite_decnumFixed_exactSumSignedCoefficient",
        "Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue",
        "Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0ValueOptionShared0Number",
        "Tuple.Insts.CoreOpsFunctionFnMutTupleShared0ValueOptionShared0Number",
        "core.slice.iter.Iter.Insts.CoreCloneClone"))]
unexpected = set(core) - set(domain) - set(nonzero) - set(copied) - linked - {
    "alloc.vec.Vec.truncate", workspace + "SignedWords", "feelite_decnum.fixed_sqrt.FixedSqrtError",
    "feelite_decnum.fixed_sqrt.NonnegativeRadicand",
    "feelite_decnum.fixed_sqrt.NonnegativeRadicand.without_padding"}
if unexpected:
    raise ValueError(f"Unlinked declarations: {sorted(unexpected)}")

lines = ["import NormalizeReference.NumberDomainProbe", "import SampleRatioProbe", "",
         "open Aeneas Aeneas.Std Result ControlFlow Error", "",
         "set_option linter.unusedVariables false", "", "noncomputable section", "",
         "namespace RootCall", "", "open feelite", ""]
lines.extend(f"abbrev {name} := feelite_decnum.{name}" for name in nonzero)
lines.extend(f"abbrev {name} := feelite.{name}" for name in shared)
lines.extend(["", "namespace alloc.vec.Vec", "export feelite_decnum.alloc.vec.Vec (truncate)",
              "end alloc.vec.Vec"])
for name in copied:
    body = core[name]
    if opaque_product(body) and name not in {"value.Entry", "value.ValueLayout", workspace + "combine_ordered"}:
        raise ValueError(f"Extracted root declaration has no body: {name}")
    if name == workspace + "add_into":
        order = workspace + "signed_order"
        call = order + " a b"
        if body.count(call) != 1:
            raise ValueError("Expected one signed order call")
        body = body.replace(call, order + ".byOp a b")
    lines.extend(["", body])
lines.extend(["", "end RootCall", ""])
output.write_text("\n".join(lines))
