# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import copied, statements, unrecorded


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old[:112]}")
    return text.replace(old, new)


def link(text, name, signature):
    header = "axiom " + name
    old = text[text.index(header):].split("\n\n", 1)[0]
    if " ".join(old.split()) != header + " : " + signature:
        raise ValueError(f"Unexpected signature of {name}")
    return once(unrecorded(text, old), old, f"def {name} :\n  {signature} :=\n  feelite.{name}")


here = regenerated_models(__file__)
out = Path(sys.argv[1])
conversions = source_path(here, "FailureConversions.lean").read_text()
data = statements(conversions)
diagnostic = "diagnostic.Diagnostic"
binding = "environment.BindingError"
runtime = "outcome.RuntimeFailure"
failure = "eval.failure.EvaluationFailure"
payload = "outcome.HostErrorPayload"
direct = failure + ".Insts.CoreConvertFromDiagnostic.from"
convert = failure + ".Insts.CoreConvertFromRuntimeFailure.from"
report = runtime + ".Insts.CoreConvertFromDiagnostic.from"
if data.keys() != {diagnostic, binding, payload, runtime, failure, direct, convert, report}:
    raise ValueError("Unexpected failure conversion declarations")
for name in (diagnostic, payload):
    if data[name] != f"axiom {name} : Type":
        raise ValueError(f"Unexpected opaque type {name}")
for name in (direct, convert, report):
    if not data[name].startswith(f"def {name}\n") or "sorry" in data[name]:
        raise ValueError(f"Missing extracted conversion {name}")

pre = out / "NormalizeReference" / "NumberDomainProbe.lean"
domain = pre.read_text()
if "structure diagnostic.Diagnostic where" not in domain:
    raise ValueError("Missing the concrete diagnostic type")
marker = "/-- [feelite::outcome::RuntimeFailure]"
prefix, rest = domain.split(marker)
types = "\n\n".join(copied(conversions, n, ("@[discriminant isize]\n" if n != payload else "") + data[n])
                     for n in [binding, payload])
domain = prefix + types + "\n\n" + marker + rest
domain = once(domain, "axiom outcome.RuntimeFailure : Type", "@[discriminant isize]\n" + data[runtime])
domain = once(domain, data[failure], "\n\n".join(
    [data[failure], *(copied(conversions, n, data[n]) for n in [direct, convert, report])]))
pre.write_text(domain)

def debit_projection(text):
    key = "eval.state.Evaluation.spend_data"
    debit = key + "_debit"
    start = text.index(f"\ndef {key}\n") + 1
    body = text[start:].split("\n\n", 1)[0]
    header, computation = body.split("  := do\n")
    wanted = (f"def {key} (self : eval.state.Evaluation) (span : diagnostic.Span) "
              "(operation : Str) (units : Std.Usize) : "
              "Result ((core.result.Result Unit outcome.RuntimeFailure) × eval.state.Evaluation)")
    if " ".join(header.split()) != wanted:
        raise ValueError("Unexpected spend_data signature")
    computation = once(computation, "self.context", "context")
    computation = once(computation, "self.operations", "remaining")
    computation = once(computation, ", { self with operations := val })", ", val)")
    first = ", self)"
    if computation.count(first) != 2:
        raise ValueError("Unexpected spend_data refusal writeback")
    computation = computation.replace(first, ", remaining)")
    if "self" in computation:
        raise ValueError("Unexpected dependency on evaluation state in spend_data")
    projection = (f"def {debit}\n"
                  "  (context : evaluation_context.EvaluationContext) (remaining : Std.Usize)\n"
                  "  (span : diagnostic.Span) (operation : Str) (units : Std.Usize) :\n"
                  "  Result ((core.result.Result Unit outcome.RuntimeFailure) × Std.Usize) := do\n"
                  + computation)
    return once(text, "end PowerBudgetExtract\n", projection + "\n\nend PowerBudgetExtract\n")


budget = source_path(here, "OperationBudgetProbe.lean").read_text()
budget = link(budget, report, diagnostic + " → Result " + runtime)
(out / "OperationBudgetProbe.lean").write_text(debit_projection(budget))

binary = source_path(here, "BinaryCalls.lean").read_text()
for name, arg in [(direct, diagnostic), (convert, runtime)]:
    binary = link(binary, name, "PowerBudgetExtract." + arg + " → Result feelite." + failure)
(out / "BinaryCalls.lean").write_text(binary)
