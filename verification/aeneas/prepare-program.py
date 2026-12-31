# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import re
import sys


def replace(text, before, after, count=1):
    if text.count(before) != count:
        raise ValueError("Unexpected Program link: " + before[:80])
    return text.replace(before, after)


def observe(text):
    regions = []
    for name, called, target, count in (
        ("eval.evaluate_host_aware", "eval.source_eval.evaluate e program registers steps",
         "LinearExactExtract.eval.source_eval.evaluate.observed polls e program registers steps", 1),
        ("program.Program.run", "eval.evaluate_host_aware ",
         "eval.evaluate_host_aware.observed polls ", 2),
        ("program.Program.evaluate_with_context", "program.Program.run self",
         "program.Program.run.observed polls self", 1),
    ):
        head = "def " + name + "\n"
        start = text.index(head)
        body = text[start:text.index("\n\n", start)]
        observed = replace(body, head, f"def {name}.observed (polls : PowerBudgetExtract.Poll)\n")
        regions.append(replace(observed, called, target, count))
    end = "end ProgramExtract\n"
    return replace(text, end, "\n\n".join(regions) + "\n\n" + end)


def modules(roots, *goals):
    selected = {}

    def visit(module):
        if module in selected:
            return
        path = module.replace(".", "/") + ".lean"
        for root in roots:
            source = source_path(root, path)
            if source.is_file():
                selected[module] = root
                for names in re.findall(r"(?m)^(?:(?:public|meta|private) )?import ([\w. ]+)$",
                                        source.read_text()):
                    for name in names.split():
                        visit(name)
                return

    for goal in goals:
        visit(goal)
    for module, root in selected.items():
        print(root, module.replace(".", "/"), sep="\t")


def storage_contracts(here):
    parts = ["""import BoundarySpec
import NumberStorageSpec
import DecimalClassificationProved

open Aeneas Aeneas.Std Feelite.BoundarySpec Feelite.RestatementView
open Feelite.DecimalStorage (Fits)
open feelite.number (WideSlots)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal FixedExactError)

noncomputable section
"""]
    for filename, namespace, names in (
        ("SumFinish.lean", "Feelite.SumBoundary", ("StorageContractsFor", "storageChoice", "StorageReturnsAt")),
        ("ProgramSum.lean", "Feelite.ProgramSum", ("KernelReturnsAt", "KernelPublicationReads", "EmptyKernelContent")),
    ):
        source = source_path(here, filename).read_text()
        parts.append(f"namespace {namespace}")
        for name in names:
            definition, = re.findall(rf"(?ms)^def {name}\b.*?(?=\n\n\S)", source)
            parts.append(definition)
        parts.append(f"end {namespace}")
    return "\n\n".join(parts) + "\n"


def prepare(here, compiled, out):
    out.mkdir()
    public = compiled / "LinearProgramProof"
    expression = compiled / "ExpressionProof"
    body = (public / "ProgramEvaluation.lean").read_text()
    body = replace(body, "import LinearModel", "import StackObservations")
    body = re.sub(r"\bLinearExtract\.", "LinearExactExtract.", body)
    (out / "ProgramEvaluation.lean").write_text(observe(body))
    division = (here / "BinaryDivision.lean").read_text()
    division = replace(division, "import BinaryArithmetic", "import DirectArithmetic")
    division = replace(division, "import NumberParts", "import CoreWorld.NumberParts")
    division = replace(division, "open private build_operand from NumberParts",
                       "open private build_operand from CoreWorld.NumberParts\nopen feelite.Feelite")
    (out / "BinaryDivision.lean").write_text(division)
    (out / "ProgramKernelContracts.lean").write_text(storage_contracts(here))
    modules((out, public, expression, compiled / "ExactProof", compiled, here), "ProgramExact", "ProgramEvaluator", "NumericToken")


if __name__ == "__main__":
    prepare(Path(__file__).resolve().parent, *map(Path, sys.argv[1:]))
