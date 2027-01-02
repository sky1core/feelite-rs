# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import re
import sys

from aeneas_declarations import arrow_type, declarations, statement, unrecorded
from prepare_bindings import decl


source, numbers, output = map(Path, sys.argv[1:])
text = source.read_text()
model = declarations(numbers.read_text())
shared = set()
exact_operand = "number.Number.exact_operand"
deref = "alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref"
for name in re.findall(r"(?m)^(?:def|axiom|structure|inductive)\s+(\S+)", text):
    if name in {"alloc.rcs.arc.Arc", deref, "number.Number.from_u64", "number.decimal_text.render_public"} or name not in model:
        continue
    block = model[name] + "\n\n"
    if name == exact_operand:
        body = statement(model[name])
        stub = decl(text, name)
        if stub.split() != f"axiom {name} : {arrow_type(name, body)}".split():
            sys.exit(f"Different string conversion signature: {name}")
        block = model[name].removesuffix(body) + stub + "\n\n"
    if text.count(block) != 1:
        sys.exit(f"Different string conversion declaration: {name}")
    text = text.replace(block, "")
    shared.add(name)
needed = {"number.Number", "number.Number.public_domain", "number.Number.render_checked_digits",
          "number.Repr", "number.WideNumber", "number.NarrowNumber", "number.NarrowFlags",
          "number.NarrowFlags.public_domain", exact_operand,
          "number.decimal_text.PlainDecimal", "number.decimal_text.PlainDecimal.as_str",
          "number.decimal_text.PlainDecimal.as_bytes",
          "diagnostic.Diagnostic", "eval.failure.EvaluationFailure", "eval.failure.semantic_stop"}
if not needed <= shared:
    sys.exit(f"Missing conversion dependencies: {sorted(needed - shared)}")

start = text.index("/-- [feelite::number::{feelite::number::Number}::from_u64]")
end = text.index("/-- [feelite::syntax::ast::ScalarConversion]", start)
if set(declarations(text[start - 1:end])) != {"number.Number.from_u64", "eval.builtin_list.count"}:
    sys.exit("Unexpected slice length witness")
text = text[:start] + text[end:]
if text.count("namespace RenderExtract\n") != 1 or text.count(model["alloc.rcs.arc.Arc"]) != 1:
    sys.exit("Unexpected string conversion model")
if text.count(model[deref] + "\n\n") != 1:
    sys.exit("Different string collection Arc dereference")

def once(old, new):
    global text
    if text.count(old) != 1:
        sys.exit(f"Unexpected string accounting declaration: {old[:70]}")
    text = text.replace(old, new)


def written(old, new):
    """Replaces the declaration `old` by `new` without its extractor record."""
    global text
    text = unrecorded(text, old)
    once(old, new)


if not {"core.iter.traits.iterator.Iterator.fold.default",
        "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold"} <= shared:
    sys.exit("Different slice fold")
if "\ndef number.decimal_text.render_public\n" not in "\n" + model["number.decimal_text.render_public"]:
    sys.exit("No body of the decimal text")
written("""axiom number.decimal_text.render_public
  :
  feelite_decnum.fixed_exact.normalized.FixedExactDecimal → Result
    number.decimal_text.PlainDecimal

""", "")
written("axiom eval.state.Evaluation : Type",
        "abbrev eval.state.Evaluation := PowerBudgetExtract.eval.state.Evaluation")
written("""axiom eval.state.Evaluation.memory_remaining
  : eval.state.Evaluation → Result Std.Usize""",
        "abbrev eval.state.Evaluation.memory_remaining := BinaryExtract.eval.state.Evaluation.impl.memory_remaining")
written("""axiom eval.state.Evaluation.spend_memory
  :
  eval.state.Evaluation → diagnostic.Span → Str → Std.Usize → Result
    ((core.result.Result Unit eval.failure.EvaluationFailure) ×
    eval.state.Evaluation)""",
        "abbrev eval.state.Evaluation.spend_memory := BinaryExtract.eval.state.Evaluation.spend_memory")
written("""axiom eval.account_data
  :
  eval.state.Evaluation → diagnostic.Span → Str → Std.Usize → Result
    ((core.result.Result Unit outcome.RuntimeFailure) × eval.state.Evaluation)""",
        "abbrev eval.account_data := PowerBudgetExtract.eval.account_data")
written("""axiom eval.failure.EvaluationFailure.Insts.CoreConvertFromRuntimeFailure.from
  : outcome.RuntimeFailure → Result eval.failure.EvaluationFailure""",
        """abbrev eval.failure.EvaluationFailure.Insts.CoreConvertFromRuntimeFailure.from :=
  BinaryExtract.eval.failure.EvaluationFailure.Insts.CoreConvertFromRuntimeFailure.from""")
iterator = "coreitertraitscollectIntoIteratorT1SharedAValueClause0_IntoIterInst.iteratorInst"
contents = decl(text, "eval.contents")
written(contents, contents.replace(iterator + ".fold",
                                   "feelite.core.iter.traits.iterator.Iterator.fold.default " + iterator))

text = "import NumberDomainProbe\nimport BinaryCalls\n\nopen Aeneas Aeneas.Std Result ControlFlow Error\n\nset_option linter.dupNamespace false\nset_option linter.unusedVariables false\n\n" + text[
    text.index("noncomputable section\n"):]
text = text.replace("namespace RenderExtract", "namespace RenderExtract\n\nopen feelite")
written("axiom alloc.rcs.arc.Arc (T : Type _) : Type", "structure alloc.rcs.arc.Arc (T : Type) : Type where\n  val : T")
text = re.sub(r"(?<![.\w])number\.(?=(?:Number|decimal_text)\.)", "feelite.number.", text)
text = re.sub(r"(?<![.\w])(?<!def )(?<!theorem )value\.(?=(?:Value|Collection|Entry)\.)",
              "RenderExtract.value.", text)
text = text.replace("value.Value (core.convert.FromSame", "RenderExtract.value.Value (core.convert.FromSame")
output.write_text(text)
