# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import re
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, copied, declarations, rewritten, statement
from prepare_bindings import decl as get, once as replace, typed_none


def shared_names(raw, groups):
    names = {}
    for group, prefix, keys in groups:
        for name in keys:
            code = statement(raw[name])
            if code != statement(group[name]):
                raise ValueError("Scalar declaration differs: " + name)
            names[name] = prefix + name
            for case in re.findall(r"^\| (\w+) :", code, re.M):
                names[name + "." + case] = prefix + name + "." + case
    return names


def qualify(code, names):
    identifier = re.compile(r"\b[A-Za-z_]\w*(?:\.\w+)+\b")
    linked = identifier.sub(lambda m: names.get(m[0], m[0]), code)
    if code.split('"')[1::2] != linked.split('"')[1::2]:
        raise ValueError("Changed literal in scalar extraction")
    return linked


def link(here, source, operand, output):
    text = source.read_text()
    raw = declarations(text)
    operands = declarations(operand.read_text())
    domain = declarations(source_path(here, "NumberDomainProbe.lean").read_text())
    outcome = source_path(here, "OutcomeCalls.lean").read_text()
    builtin = "syntax.names.ScalarBuiltin"
    scalar, = (block for block in outcome.split("\n\n") if "\ninductive " + builtin + " " in block)
    if "sorry" in text or "native_decide" in text:
        raise ValueError("Incomplete scalar translation")
    names = shared_names(raw, (
        (operands, "OperandCall.", ("alloc.rcs.arc.Arc", "value.Entry", "value.ValueLayout",
                                    "value.CollectionBacking", "value.Collection", "value.FunctionValue",
                                    "number.Number", "value.Value")),
        (domain, "feelite.", ("diagnostic.Span", "feelite_decnum.DecimalScale",
                              "feelite_decnum.fixed_division.CompactDivisionKind",
                              "feelite_decnum.quantize.RoundingMode", "eval.builtin_scalar.ParityTest",
                              "number.render_segments.DigitDomain", "number.WideNumber",
                              "number.WideSlots")),
        ({builtin: scalar}, "OutcomeCall.", (builtin,)),
    ))
    failure = "eval.failure.EvaluationFailure"
    if statement(raw[failure]) != f"axiom {failure} : Type" or not statement(domain[failure]).startswith("inductive "):
        raise ValueError("Unexpected evaluation failure type")
    names[failure] = "feelite." + failure
    for name in ("number.Number.absolute", "eval.builtin_scalar.fixed_division", "eval.builtin_scalar.modulo",
                 "eval.builtin_scalar.parity", "eval.builtin_scalar.round", "eval.builtin_scalar.quantize_target",
                 "eval.builtin_scalar.issue"):
        target = statement(domain[name]).replace("(«name» :", "(name :")
        expected = "axiom " + name + " : " + arrow_type(name, target)
        if " ".join(statement(raw[name]).split()) != expected:
            raise ValueError("Scalar callee differs: " + name)
        names[name] = "feelite." + name
    for name in ("eval.builtin_scalar.operation", "eval.builtin_scalar.evaluate"):
        if not statement(raw[name]).startswith("def " + name):
            raise ValueError("Missing scalar definition: " + name)

    module = "module\npublic import Aeneas\n@[expose] public section"
    header = text.split("/--", 1)[0]
    if header.count(module) != 1 or not header.rstrip().endswith("namespace ScalarExtract"):
        raise ValueError("Unexpected scalar header")
    header = header.replace(module, "import OutcomeCalls")
    result = [header.rstrip()]
    for name, block in raw.items():
        if name in names:
            continue
        code = statement(block)
        linked = qualify(code, names)
        result.append(rewritten(block, code, linked))
    result.append("end ScalarExtract")
    output.write_text("\n\n".join(result) + "\n")


def link_binding(here, source, operand, output):
    text = source.read_text()
    if "sorry" in text or "native_decide" in text:
        raise ValueError("Incomplete numeric argument translation")
    raw = declarations(text)
    operands = declarations(operand.read_text())
    domain = declarations(source_path(here, "NumberDomainProbe.lean").read_text())
    scalar = declarations(source_path(here, "ScalarCalls.lean").read_text())
    names = shared_names(raw, (
        (operands, "OperandCall.", ("value.Value", "number.Number")),
        (domain, "feelite.", ("diagnostic.Span", "eval.failure.EvaluationFailure")),
        (scalar, "", ("eval.builtin_binding.NumericArity",)),
    ))
    checker = "eval.builtin_binding.check_numeric_arguments"
    body = statement(raw[checker]).replace("(«name» :", "(name :")
    signature = "axiom " + checker + " : " + arrow_type(checker, body)
    if qualify(signature, names) != " ".join(statement(scalar[checker]).split()):
        raise ValueError("Numeric argument call signature differs")
    required = {
        "Shared0T.Insts.CoreCloneClone", "Shared0T.Insts.CoreMarkerCopy",
        "core.iter.adapters.copied.Copied", "core.iter.traits.iterator.Iterator.copied.default",
        "core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator.next",
        "core.iter.adapters.copied.Copied.Insts.CoreIterTraitsIteratorIterator",
        "syntax.forms.Element", "syntax.forms.Formal", "eval.builtin_binding.ArgumentMatch",
    }
    for name in (checker, "eval.builtin_binding.conforms", "eval.builtin_binding.match_candidates",
                 "eval.builtin_binding.check_match"):
        if not statement(raw[name]).startswith("def " + name + "\n"):
            raise ValueError("Missing numeric argument definition: " + name)
        required.add(name)
    if not required <= raw.keys():
        raise ValueError("Incomplete numeric argument declarations")
    result = []
    for name, block in raw.items():
        if name not in required and not name.startswith("syntax.forms.Formal.Insts."):
            continue
        code = qualify(statement(block), names)
        if code.startswith("impl_def "):
            code = "def " + code.removeprefix("impl_def ")
        if "@[reducible" in block:
            code = "@[reducible]\n" + code
        if name == "eval.builtin_binding.match_candidates":
            result.append(rewritten(block, statement(block), typed_none(code, "eval.builtin_binding.ArgumentMatch")))
        else:
            result.append(copied(text, name, code))
    output.write_text("\n\n".join(result) + "\n")


def compact(source):
    return " ".join(source.split())


def transcendental_path(read):
    source = read("TranscendentalCallerProbe")
    code = declarations(source)
    entry = "eval.builtin_transcendental.evaluate"
    domain = read("NumberDomainProbe")
    for other, names in (
        (read("OperandProbe"), ("value.Value",)),
        (read("OutcomeProbe"), ("syntax.names.TranscendentalBuiltin",)),
        (read("ScalarProbe"), ("eval.builtin_binding.NumericArity", "eval.builtin_binding.check_numeric_arguments")),
        (domain, ("number.Number", "eval.numeric.NUMERIC_CAUSE", "number.NUMERIC_RANGE_MESSAGE",
                  "diagnostic.Diagnostic.new", "diagnostic.Diagnostic.at_operation", "diagnostic.Diagnostic.with_cause",
                  "alloc.string.String.Insts.CoreConvertFromShared0Str", "eval.failure.semantic_stop")),
    ):
        for key in names:
            if compact(get(source, key)) != compact(get(other, key)):
                raise ValueError("Different transcendental declaration: " + key)
    key = "eval.numeric.store"
    root = source_path(regenerated_models(__file__), "RootCallers.lean").read_text()
    if compact(get(source, key)) != "axiom " + key + " : " + arrow_type(key, get(root, key)):
        raise ValueError("Different numeric writer")
    key = "core.option.Option.ok_or_else"
    method = compact(get(read("HostProbe"), key))
    head, args = method.split(" (self : ")
    if (args.split(" := ")[0] != "Option T) (err : F) : Result (core.result.Result T E)" or
            compact(get(source, key)) != "axiom " + head[4:] + " : Option T → F → Result (core.result.Result T E)"):
        raise ValueError("Different option error adapter")

    wrap = "Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue"
    exp = "eval.builtin_transcendental.exp"
    names = [key for key in code if key in ("value.Value.Number.constructor", exp) or
             key.startswith((wrap, entry, exp + ".closure"))]
    text = "\n\n".join(statement(code[key]) for key in names)
    if "axiom " in text or "sorry" in text or text.count(":= do") != 8:
        raise ValueError("Incomplete transcendental calls")
    adapted = {
        "(tupled_args : feelite_decnum.fixed_exp_log.FixedExpLogError)":
            "(_tupled_args : feelite_decnum.fixed_exp_log.FixedExpLogError)",
    }
    for old in adapted:
        replace(text, old, old)
    qualified = (
        ("OperandCall", r"value\.Value(?!\.Number\.constructor)"),
        ("OutcomeCall", r"syntax\.names"),
        ("RootCall", r"eval\.numeric\.store|eval\.builtin_transcendental\.sqrt"),
        ("feelite", r"number\.Number|number\.WideSlots"),
        ("ScalarExtract", r"eval\.builtin_binding"),
        ("TransCall", r"feelite_decnum\.positive_decimal\.PositiveDecimal\.new"),
        ("feelite", r"diagnostic\.(?:Diagnostic|Span)|eval\.failure\.(?:EvaluationFailure|semantic_stop)|"
                    r"number\.NUMERIC_RANGE_MESSAGE|eval\.numeric\.NUMERIC_CAUSE|"
                    r"alloc\.string\.String\.Insts\.CoreConvertFromShared0Str|feelite_decnum\.DecimalScale"),
    )

    def link(declaration):
        for old, new in adapted.items():
            declaration = declaration.replace(old, new)
        for ns, names in qualified:
            declaration = re.sub(r"(?<![.\w])(?:" + names + r")\b", lambda m: ns + "." + m[0], declaration)
        return declaration

    return "\n\n".join(rewritten(code[key], statement(code[key]), link(statement(code[key]))) for key in names)


def scalar_builtin_calls(raw, output):
    def read(probe):
        path = raw / probe / (probe + ".lean")
        return re.sub(r"(?m)^(@\[[^\n]*?\]) (def |axiom )", r"\1\n\2", path.read_text())

    caller = read("ScalarCaller")
    definitions = declarations(caller)
    for source, keys in (
        (read("OutcomeProbe"), ("syntax.names.Builtin", "syntax.names.ScalarBuiltin",
                                "syntax.names.TranscendentalBuiltin", "syntax.names.RegularBuiltin",
                                "syntax.names.CollectionBuiltin", "syntax.names.ListBuiltin", "syntax.names.StringBuiltin")),
        (read("OperandProbe"), ("value.Value",)),
        (read("NumberDomainProbe"), ("feelite_decnum.fixed_index.FixedI64",
                                     "alloc.string.String.Insts.CoreConvertFromShared0Str",
                                     "alloc.string.String.Insts.CoreConvertFromShared0Str.from")),
        (read("BinaryProbe"), ("diagnostic.Span", "eval.state.Evaluation", "alloc.rcs.arc.Arc")),
        (read("NumberDomainProbe"), ("feelite_decnum.DecimalScale", "eval.failure.EvaluationFailure")),
    ):
        for key in keys:
            if compact(get(source, key)) != compact(get(caller, key)):
                raise ValueError("Scalar caller type differs: " + key)
    domain = read("NumberDomainProbe")
    generic = "{T0 : Type _} (coreconvertIntoT0StringInst : core.convert.Into T0 String)"
    key = "diagnostic.Diagnostic.new"
    head = replace(compact(get(domain, key)), "def " + key + " " + generic, "def " + key)
    if compact(get(caller, key)) != f"axiom {key} {generic} : " + arrow_type(key, head):
        raise ValueError("Scalar diagnostic constructor signature differs")
    for stub, source, key in ((caller, domain, "number.Number.exact_operand_ref"),
                              (caller, domain, "feelite_decnum.fixed_index.fixed_i64"),
                              (caller, domain, "diagnostic.Diagnostic.at_operation"),
                              (caller, read("TranscendentalCallerProbe"), "eval.builtin_transcendental.evaluate"),
                              (caller, read("ScalarProbe"), "eval.builtin_scalar.evaluate")):
        body = get(source, key).replace("(«name» :", "(text :")
        if compact(get(stub, key)) != "axiom " + key + " : " + arrow_type(key, body):
            raise ValueError("Scalar call signature differs: " + key)

    slots = "eval.builtin_binding.IntegerSlots"
    selected = ("value.Kinds", "eval.BuiltinArguments", slots,
                "core.slice.Slice.first", "core.option.OptionResult.transpose")
    bodies = [key for key in definitions if key.startswith(slots + ".") or key in
              ("eval.numeric.integer_argument", "eval.builtin_binding.validate_call", "eval.eval_builtin_values")]

    def qualify(key, code):
        head, tail = code.split(key, 1)
        if key.startswith(("eval.", "value.")) and code.startswith("axiom "):
            raise ValueError("Missing scalar definition: " + key)

        def prefix(ns, names):
            nonlocal tail
            tail = re.sub(r"(?<![.\w])(?:" + names + r")\b", lambda m: ns + "." + m[0], tail)

        prefix("OperandCall", r"value\.(?:Value|Collection|FunctionValue)(?!\.(?:kind|Insts))")
        prefix("OutcomeCall", r"syntax\.(?:ast|names)|logic_truth\.LogicalOp|alloc\.rcs\.arc\.Arc")
        prefix("PowerBudgetExtract", r"eval\.state\.Evaluation")
        prefix("BinaryExtract", r"eval\.failure\.EvaluationFailure(?=\.Insts)")
        prefix("ScalarExtract", r"eval\.builtin_scalar\.evaluate")
        prefix("BinaryExtract", r"eval\.data_units")
        prefix("PowerBudgetExtract", r"eval\.account_data")
        prefix("feelite", r"diagnostic\.(?:Span|Diagnostic)|eval\.failure\.EvaluationFailure|"
                          r"outcome\.RuntimeFailure|feelite_decnum\.DecimalScale")
        if key == "eval.numeric.integer_argument":
            prefix("feelite", r"number\.Number\.exact_operand_ref|feelite_decnum\.fixed_index|"
                              r"alloc\.string\.String\.Insts\.CoreConvertFromShared0Str")
        if key == "eval.builtin_binding.validate_call":
            for arg in ("span", "operation", "args"):
                tail = replace(tail, "(" + arg + " :", "(_" + arg + " :")
        return head + key + tail

    blocks = [copied(caller, key, qualify(key, statement(definitions[key]))) for key in selected + tuple(bodies)]
    blocks.insert(len(selected), transcendental_path(read))
    output.write_text("\n\n".join(blocks) + "\n")


if __name__ == "__main__":
    here = regenerated_models(__file__)
    if sys.argv[1] == "--binding":
        link_binding(here, *map(Path, sys.argv[2:]))
    elif sys.argv[1] == "--caller":
        scalar_builtin_calls(*map(Path, sys.argv[2:]))
    else:
        link(here, *map(Path, sys.argv[1:]))
