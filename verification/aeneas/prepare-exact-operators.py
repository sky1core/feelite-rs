# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import re
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import TOKEN, arrow_type, copied, declarations, recorded, statement, statements, unrecorded
from prepare_bindings import operands


def once(body, old, new):
    if body.count(old) != 1:
        raise ValueError(f"Expected one {old[:80]}")
    return body.replace(old, new)


def compact(code):
    return " ".join(code.split())


NORMALIZED = "fixed_exact.normalized."


def require_linked_callees(name, body, product_definitions, linked):
    mentioned = {token.removeprefix("_root_.") for token in TOKEN.findall(body.partition(":=")[2])}
    calls = mentioned & product_definitions
    missing = sorted(calls - linked)
    if missing:
        raise ValueError(f"Unlinked product calls in {name}: {', '.join(missing)}")


def link_normalization(text, arithmetic):
    core = statements(text)
    shared_functions = {NORMALIZED + name for name in ("ExactDecimal.ZERO", "StoredCoefficient.decimal")}
    checked_normalize = NORMALIZED + "normalize"
    linked = shared_functions | {checked_normalize}
    product_definitions = {
        name.removeprefix("feelite_decnum.")
        for name, declaration in core.items()
        if declaration.split(None, 1)[0] in {"def", "impl_def", "axiom"}
        and (name.startswith("feelite_decnum.") or ".Insts.Feelite_decnum" in name)
    }

    def link(name, constructors=(), fields=(), parameters=""):
        nonlocal text
        product = "feelite_decnum."
        target = product + name
        local = target if target in core else name
        before, independent = core[local], arithmetic[name]
        qualified = re.sub(r"\bfeelite_decnum\.", "", before)
        extracted = ""
        if name == checked_normalize:
            extracted = once(before, f"def {local}\n", f"def {local}.extracted\n") + "\n\n"
        elif compact(qualified) != compact(independent):
            raise ValueError(f"Different extracted normalization declaration: {local}")
        elif before.split(None, 1)[0] in {"def", "impl_def", "abbrev"}:
            require_linked_callees(name, qualified, product_definitions, linked)
        alias = "def" if before.split()[0] in {"def", "abbrev"} else "abbrev"
        new = f"{alias} {local} := @_root_.{target}"
        if constructors:
            new += f"\nnamespace {local}"
            for constructor in constructors:
                new += f"\n@[match_pattern] abbrev {constructor} := @_root_.{target}.{constructor}"
            for field in fields:
                new += (f"\nabbrev {field} (self : {local}{parameters}) :="
                        f" _root_.{target}.{field} self")
            new += f"\nend {local}"
        text = once(unrecorded(text, before), before, extracted + new)

    for name, constructors, fields, parameters in (
        ("NarrowDecimal", ("mk",), ("coefficient", "exponent", "negative"), ""),
        ("ExactDecimal", ("Narrow", "Wide"), (), ""),
        ("FixedExactError", ("Unrepresentable",), (), ""),
        ("StoredCoefficient", ("Narrow", "Wide"), (), ""),
        ("Normalization", ("mk",), ("is_zero", "strip", "pad"), " C"),
        ("NormalizationBuffer", ("mk",), ("words_mut",), " C"),
        ("WideNormalization", ("mk",), ("words", "used"), " C"),
    ):
        link(NORMALIZED + name, constructors, fields, parameters)

    for name in sorted(shared_functions):
        link(name)
    link(checked_normalize)
    return text


def materialize(here, raw, dest):
    source = raw.read_text()
    data = statements(source)
    root = statements(source_path(here, "RootCallers.lean").read_text())
    arc = "alloc.rcs.arc.Arc"
    if compact(data[arc]) != "axiom alloc.rcs.arc.Arc (T : Type _) : Type":
        raise ValueError("Unexpected publication Arc declaration")
    for key in ("value.Entry", "value.CollectionBacking", "value.Collection", "value.FunctionValue",
                "value.Value"):
        if compact(data[key]) != compact(root[key]):
            raise ValueError("Publication value differs from RootCallers: " + key)
    if compact(root[arc]) != f"abbrev {arc} := feelite.{arc}":
        raise ValueError("Unexpected publication Arc link from RootCallers")
    source = once(unrecorded(source, data[arc]), data[arc], root[arc])
    source = once(source, "public import Aeneas\n",
                  "public import Aeneas\npublic import NormalizeReference.NumberDomainProbe\n")
    source = once(source, "value.Value.Number number =>", "value.Value.Number n =>")
    source = once(source, "number.Number.public_domain number", "number.Number.public_domain n")
    source = once(source, "(value : value.Value)", "(v : value.Value)")
    dest.write_text(once(source, "value.Value.numeric_domain value", "value.Value.numeric_domain v"))


def publication(here, out):
    source = source_path(here, "PublicationProbe.lean").read_text()
    data = statements(source)
    core = statements(source_path(here, "NumberDomainProbe.lean").read_text())
    operand = source_path(here, "OperandCalls.lean").read_text()
    number = "number.Number"
    if compact(operand).count(f"abbrev {number} := feelite.{number}") != 1:
        raise ValueError("Publication operand number alias differs")
    for key in ("alloc.rcs.arc.Arc", "value.CollectionBacking", "value.Value", "value.Collection",
                "value.Entry", "value.FunctionValue"):
        if compact(operand).count(compact(data[key])) != 1:
            raise ValueError("Publication operand mismatch: " + key)
    for key in (number, "number.Repr", "number.WideNumber", "number.NarrowNumber", "number.NarrowFlags",
                "number.Number.public_domain", "number.NarrowFlags.public_domain",
                "number.render_segments.DigitDomain", "number.NUMERIC_RANGE_MESSAGE",
                "diagnostic.Span", "diagnostic.Diagnostic", "diagnostic.Diagnostic.new",
                "diagnostic.Diagnostic.at_operation", "diagnostic.Diagnostic.with_cause",
                "eval.failure.EvaluationFailure", "eval.failure.semantic_stop",
                "eval.numeric.NUMERIC_CAUSE", "alloc.string.String.Insts.CoreConvertFromShared0Str"):
        if compact(data[key]) != compact(core[key]):
            raise ValueError("Publication definition differs: " + key)
    pieces = ["import OperandCalls",
              "open Aeneas Aeneas.Std Result\nnoncomputable section\nnamespace PublicationExtract"]
    for key in ("core.result.Result.err", "value.Kinds", "value.LayoutUse",
                "value.ValueLayout", "value.Collection.layout", "value.Value.numeric_domain",
                "number.DigitDomain.diagnostic_fields", "eval.publication.validate"):
        body = data[key]
        if key in ("value.Value.numeric_domain", "number.DigitDomain.diagnostic_fields",
                   "eval.publication.validate") and not body.startswith("def " + key + "\n"):
            raise ValueError("Expected an extracted publication body: " + key)
        lead, rest = body.split(key, 1)
        rest = re.sub(r'\bvalue\.(?:Value|Collection)\b(?!\.(?:layout|numeric_domain))',
                      lambda m: "OperandCall." + m[0], rest)
        rest = re.sub(r'\b(?:number\.(?:Number|render_segments|NUMERIC_RANGE_MESSAGE)|diagnostic\.|'
                      r'eval\.(?:failure|numeric)\.|alloc\.string\.)', lambda m: "feelite." + m[0], rest)
        pieces.append(copied(source, key, lead + key + rest))
    pieces.append("end PublicationExtract\nend\n")
    (out / "NumberPublication.lean").write_text("\n\n".join(pieces))


def number_domain(text, arithmetic):
    text = once(text, "public import DecimalOperandTypes\n", "public import ExactArithmeticProbe\n")
    norm = "fixed_exact.normalized."
    division = statements(source_path(Path(__file__).resolve().parent, "DivisionProbe.lean").read_text())
    for name in ("FixedExactDecimal", "ExactDecimalRef"):
        key = norm + name
        original = "feelite_decnum." + key
        reference = f"feelite_decnum.NormalizeReference{name}"
        alias = f"abbrev {original} := {reference}"
        reference_alias = f"abbrev {reference} := {original}"
        if (text.count(alias) != 1 or text.count(reference_alias) != 1
                or arithmetic[key].split() != division[key].split()):
            raise ValueError(f"Unexpected exact arithmetic type link: {original}")
    mode = "radix_carry.LimbOp"
    enum = arithmetic[mode]
    if enum.split() != f"inductive {mode} where | Add : {mode} | Subtract : {mode}".split():
        raise ValueError("Unexpected limb operations")
    header = '@[rust_type "feelite_decnum::radix_carry::LimbOp"]\n'
    path = "feelite_decnum." + mode
    enum = enum.replace(mode, path)
    if text.count(header + enum) != 1:
        raise ValueError(f"Expected one extracted {path}")
    text = once(unrecorded(text, enum), enum,
                f"abbrev {path} := _root_.{path}\n"
                f"namespace {path}\nexport _root_.{path} (Add Subtract)\nend {path}")
    raw_arithmetic = source_path(Path(__file__).resolve().parent, "ExactArithmeticProbe.lean").read_text()
    raw_declarations = statements(raw_arithmetic)
    core = statements(text)
    for width in ("I64", "U64"):
        name = f"{width}.Insts.CoreConvertTryFromI128TryFromIntError.try_from"
        path = (f"core::convert::num::{{core::convert::TryFrom<{width.lower()}, i128, "
                "core::num::error::TryFromIntError>}::try_from")
        signature = f"Std.I128 → Result (core.result.Result Std.{width} core.num.error.TryFromIntError)"
        before = core[name]
        for model, declaration in ((text, before), (raw_arithmetic, raw_declarations[name])):
            if f'rust_fun "{path}"' not in compact(recorded(model, declaration)):
                raise ValueError(f"Different extracted conversion path: {name}")
        if compact(before) != f"axiom {name} : {signature}":
            raise ValueError(f"Different Core conversion signature: {name}")
        if arrow_type(name, arithmetic[name]) != signature:
            raise ValueError(f"Different independent conversion signature: {name}")
        text = once(unrecorded(text, before), before, f"def {name} : {signature} := _root_.feelite_decnum.{name}")
    return link_normalization(text, arithmetic)


def operators(here):
    s = (here / "BinaryArithmetic.lean").read_text()
    s, _ = s.split("open OperatorOperands (isPlus)")
    namespace = "namespace Feelite.BinaryArithmetic"
    imports, body = s.split(namespace)
    if imports != "import PowerBinary\n\n":
        raise ValueError("Unexpected imports in BinaryArithmetic")
    s = "import DirectCalls\nimport OperatorOperands\n\n" + namespace + body
    source = (here / "PowerBinary.lean").read_text()
    packet, = (row for row in source.splitlines() if row.startswith("abbrev Packet :="))
    s = once(s, "open PowerBinary (Packet)", packet)
    p = (here / "BinaryNumbers.lean").read_text()
    direct = p[p.index("def direct : Operation"):p.index("def Checks.exact_operations")]
    return s + direct + "end Feelite.BinaryArithmetic\n"


def prepare(here, compiled, dest):
    dest.mkdir()
    written = set()
    visiting = []
    division_import = None

    def write(name, data):
        file = dest / (name.replace(".", "/") + ".lean")
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(data)

    def copy(module):
        nonlocal division_import
        if module in written or module.split(".")[0] in {"Aeneas", "Mathlib", "Batteries", "Init"}:
            return
        if module in visiting:
            raise ValueError("Cyclic exact arithmetic imports: " + " → ".join([*visiting, module]))
        visiting.append(module)
        if module == "DivisionProbe":
            division_import = " → ".join(visiting)
        rel = module.replace(".", "/") + ".lean"
        if module == "LimbDigitsCall" or module.startswith("NormalizeDivisionReference."):
            file = compiled / rel
            if not file.is_file():
                raise FileNotFoundError(f"Missing prepared exact arithmetic dependency: {file}")
        else:
            file = next((source_path(d, rel) for d in (dest, compiled, here) if source_path(d, rel).is_file()), None)
        if file is None:
            raise FileNotFoundError(f"Missing exact arithmetic dependency: {module}")
        body = file.read_text()
        if module in ("OrderRestatementView", "CoreWorld.OrderRestatementView"):
            body = re.sub(r"(?m)^import NumberProbe$", "import NormalizeReference.NumberDomainProbe", body)
        if module.startswith("CoreWorld."):
            body = body.replace("import CoreWorld.NumberContractDefinitions",
                                "import NormalizeReference.CoreWorld.NumberContractDefinitions")

            def qualify(line):
                return re.sub(r"(?<![.\w])feelite_decnum\b", "_root_.feelite.feelite_decnum", line[0])
            body = re.sub(r"(?m)^open .+$", qualify, body)
        if module in ("RoundedPowerDigitWriter", "RoundedPowerWriterTrim"):
            body = once(body, "import RoundedPowerExtractedSpec\n", "import ExactLimbs\n")
        for dep in re.findall(r"^(?:public )?import\s+([\w.]+)", body, re.M):
            copy(dep)
        write(module, body)
        visiting.pop()
        written.add(module)
        print(module.replace(".", "/"))

    core = (compiled / "NormalizeReference/NumberDomainProbe.lean").read_text()
    arithmetic = (compiled / "ExactArithmeticProbe.lean").read_text()
    name = "core.slice.Slice.first_mut"
    declaration = declarations(arithmetic)[name]
    if core.count(declaration) != 1:
        raise ValueError("Different extracted first_mut declarations")
    write("ExactFirstMut", "module\npublic import Aeneas\n@[expose] public section\n"
          "namespace feelite\nopen Aeneas Aeneas.Std Result\n\n" + declaration + "\n\nend feelite\n")
    exact = once(arithmetic, "public import Aeneas\n", "public import Aeneas\npublic import ExactFirstMut\n")
    zero = "@[global_simps, irreducible]\ndef " + NORMALIZED + "ExactDecimal.ZERO\n"
    exact = once(exact, zero, zero.replace(", irreducible", ", reducible"))
    opaque = statement(declaration)
    alias = once(opaque, "axiom " + name, "def " + name)
    write("ExactArithmeticProbe", once(unrecorded(exact, opaque), opaque, alias + " :=\n  _root_.feelite." + name))
    arithmetic_declarations = statements(arithmetic)
    arithmetic_declarations.update(statements((compiled / "DecimalOperandTypes.lean").read_text()))
    write("NormalizeReference.NumberDomainProbe",
          once(number_domain(core, arithmetic_declarations), declaration + "\n\n", ""))
    copy("NormalizeLinkEquality")
    copy("NumberDomainProbe")
    calls = (compiled / "BinaryCalls.lean").read_text()
    calls = once(calls, "import LinkedPowerCalls\n", "import RoundedPowerDriverCallees\n")
    calls = once(calls, "feelite.LinkedPower.eval.numeric.finish_integer_power",
                 "feelite.eval.numeric.finish_integer_power")
    write("DirectCalls", calls)
    write("DirectArithmetic", operators(here))
    write("OperandCalls", operands(here))
    source = (here / "RoundedPowerExtractedSpec.lean").read_text()
    limbs, = (line for line in source.splitlines() if line.startswith("def limbs ("))
    write("ExactLimbs", "import Aeneas\n\nnamespace Feelite.RoundedPowerExtracted\nopen Aeneas.Std\n\n"
          + limbs + "\n\nend Feelite.RoundedPowerExtracted\n")
    publication(here, dest)
    copy("ExactOperatorCore")
    copy("ArithmeticClassification")
    copy("ExactOperators")
    copy("RoundingStorage")
    copy("DivisionStorage")
    copy("ModuloStorage")
    copy("CoreWorld.NumberComparison")
    copy("ExactArithmeticTryFromPayload")
    copy("NormalizeDivisionReference.DivisionTryFromPayload")
    for module in ("ArithmeticCombine", "ArithmeticMultiply", "ArithmeticExchange",
                   "NormalizeDivisionReference.DivisionCombine", "NormalizeDivisionReference.DivisionMultiply",
                   "NormalizeDivisionReference.DivisionExchange"):
        copy(module)
    if division_import is not None:
        raise ValueError(f"Exact arithmetic imports the unisolated division model: {division_import}")


if __name__ == "__main__":
    base = regenerated_models(__file__)
    if sys.argv[1] == "--link-publication":
        materialize(base, *map(Path, sys.argv[2:]))
    else:
        prepare(base, *map(Path, sys.argv[1:]))
