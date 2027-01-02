# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, copied, declarations, statement, statements

source, output, roots = map(Path, sys.argv[1:])
here = regenerated_models(__file__)
text = source.read_text()
probe = declarations(text)
root = declarations(roots.read_text())
domain = declarations(source_path(here, "NumberDomainProbe.lean").read_text())
division = source_path(here, "DivisionProbe.lean").read_text()
plan = "eval.builtin_aggregate.variance.Plan"
prepare = plan + ".prepare"
basis = "eval.builtin_aggregate.variance.Basis"

terms = "eval.builtin_aggregate.nonzero_terms"
for name in (plan, basis, basis + ".sample_shift", "number.Number", "number.Number.logical_operand",
             terms + "_loop.body", terms + "_loop", terms):
    if statement(probe[name]) != statement(root[name]):
        raise ValueError(f"Variance preparation differs from RootCallers: {name}")
for name in ("Uint256", "Uint256.is_zero", "fixed_exact.normalized.FixedExactDecimal",
             "fixed_exact.normalized.FixedExactDecimal.without_padding"):
    key = "feelite_decnum." + name
    if statement(probe[key]) != statement(domain[key]):
        raise ValueError(f"Variance preparation differs from NumberDomainProbe: {key}")
steps = "wide.mean.decimal_alignment_steps"
body = statement(probe["feelite_decnum." + steps]).replace("def feelite_decnum." + steps, "def " + steps)
if division.count("\n" + body + "\n\n") != 1:
    raise ValueError("Variance alignment differs from DivisionProbe")
words = "payload.integer_words"
actual = statement(probe["feelite_decnum." + words])
expected = arrow_type(words, statements(division)[words])
if " ".join(actual.split()) != "axiom feelite_decnum." + words + " : " + expected:
    raise ValueError("Different significant word count")
constructor = "core.num.nonzero.NonZero.new"
instance = "U128.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU128Inner"
nonzero = statements(source_path(here, "NonZeroConstruction.lean").read_text())
sample = statements(source_path(here, "SampleRatioProbe.lean").read_text())
if statement(probe[constructor]).split() != nonzero[constructor].split():
    raise ValueError("Different nonzero constructor")
if statement(probe[instance]).replace("  markerCopyInst := core.num.niche_types.",
                                      "  markerCopyInst1 := core.num.niche_types.").split() != sample[instance].split():
    raise ValueError("Different u128 nonzero instance")
shared = "SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter"
if statement(probe[shared]) != statement(root[shared]):
    raise ValueError("Different variance borrow iterator")
blocks = ["import RootCallers", "open Aeneas Aeneas.Std Result ControlFlow Error",
          "noncomputable section", "namespace RootCall"]
for name, decl in probe.items():
    if name.startswith("core.iter."):
        code = statement(decl).replace("impl_def ", "def ")
        if name in root:
            if statement(root[name]).replace("impl_def ", "def ").split() != code.split():
                raise ValueError(f"Variance iterator differs from RootCallers: {name}")
        else:
            blocks.append(copied(text, name, code))
    elif name.startswith(prepare + ".closure"):
        if not statement(decl).startswith("def") or "sorry" in decl:
            raise ValueError("Missing variance preparation closure " + name)
        if name == prepare + ".closure":
            decl = decl.replace("(T1 :", "(_T1 :").replace("(Clause0_IntoIter :", "(_Clause0_IntoIter :")
        elif name.endswith(".call_mut"):
            decl = decl.replace("(coreitertraitscollectIntoIterator", "(_coreitertraitscollectIntoIterator")
        blocks.append(decl.replace("(c : " + prepare, "(_c : " + prepare))
for name in (prepare + "_loop.body", prepare + "_loop", prepare):
    body = statement(probe[name])
    if not body.startswith("def ") or "sorry" in body:
        raise ValueError("Missing variance preparation definition " + name)
    if any(body.count(key) != int(name == prepare) for key in (constructor, instance)):
        raise ValueError("Unexpected variance denominator initialization")
    blocks.append(copied(text, name, body.replace(constructor, "feelite_decnum." + constructor)
                         .replace(instance, "feelite_decnum." + instance)))
blocks.append("end RootCall")
output.write_text("\n\n".join(blocks) + "\n")
