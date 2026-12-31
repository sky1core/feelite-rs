# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from importlib import import_module
import re

from aeneas_declarations import EXTRACTOR, NAME, arrow_type, declarations, rewritten, statement
from prepare_bindings import operands, once, qualify_collection_arc


DISPATCH = {
    "LinearScalar": ("ScalarCallDispatch", "ScalarBuiltinCalls",
                     ("ScalarCalls", "TranscendentalCalls")),
    "LinearCount": ("CountCallDispatch", "CountFrameCalls", ("ScalarCalls", "IntegerValueCalls")),
    "LinearAggregate": ("AggregateCallDispatch", "AggregateBoundaryCalls",
                        ("SumLink", "MedianSortCalls", "ExactProductCallees")),
}


def extracted_blocks(source):
    blocks = {}
    for block in source.split("\n\n"):
        match = NAME.search(block) or re.search(r"(?m)^abbrev\s+(\S+)", block)
        if match:
            name = match[1]
            if name in blocks:
                raise ValueError("Duplicate call boundary declaration: " + name)
            blocks[name] = block if block.startswith(("@[", "/--")) else block[match.start():]
    return blocks


def link_iterators(blocks, other, namespace, names):
    for name in names:
        block, provider = blocks[name], other[name]
        declaration = statement(block)
        supplied = statement(provider)
        opaque = re.fullmatch(rf"axiom\s+{re.escape(name)}\s+(.*)", declaration, re.S)
        if not opaque or ":=" in declaration:
            raise ValueError(f"Expected an opaque Core declaration: {name}")
        expected = declaration
        if supplied.startswith(("def " + name, "def\n  " + name)):
            head, _, _ = supplied.partition(":=")
            axiom_signature = "axiom " + head[3:].lstrip()
            if " ".join(expected.split()) == " ".join(axiom_signature.split()):
                supplied = axiom_signature
            else:
                supplied = arrow_type(name, supplied)
                expected = opaque[1].lstrip().removeprefix(":").strip()
        if " ".join(expected.split()) != " ".join(supplied.split()):
            raise ValueError(f"Different standard declaration signature: {name}")
        paths = EXTRACTOR.findall(block)
        if (len(paths) != 1 or not paths[0][1].startswith('"core::') or
                paths != EXTRACTOR.findall(provider)):
            raise ValueError(f"Different Rust path for standard declaration: {name}")
        blocks[name] = f"abbrev {name} := @_root_.{namespace}.{name}"


def median_value_types(here, parent):
    source = (parent / "RootCallers.lean").read_text()
    root = extracted_blocks(source)
    operand = extracted_blocks(qualify_collection_arc(source_path(here, "OperandCalls.lean").read_text()))
    for name in ("Entry", "ValueLayout", "CollectionBacking", "Collection", "FunctionValue", "Value"):
        key = f"value.{name}"
        block = root[key]
        if statement(block) != statement(operand[key]) or block not in source:
            raise ValueError(f"Different median Value declaration: {key}")
        alias = f"abbrev {key} := OperandCall.{key}"
        if name == "Value":
            constructors = re.findall(r"(?m)^\| (\w+) :", statement(block))
            alias += "\n\n" + "\n".join(
                f"@[match_pattern] abbrev {key}.{ctor} := OperandCall.{key}.{ctor}"
                for ctor in constructors)
        source = once(source, block, alias)
    return "import OperandCalls\n" + source


def link_product(here, blocks):
    namespace = "feelite_decnum"
    prefix = namespace + "."
    root = prefix + "fixed_exact.product.fixed_product"
    normalize = "fixed_exact.normalized.normalize"
    core = extracted_blocks(source_path(here, "NumberDomainProbe.lean").read_text())
    provider = extracted_blocks(source_path(here, "DivisionProbe.lean").read_text())
    provider.update(extracted_blocks(source_path(here, "ExactProductCallees.lean").read_text()))
    iterator = "core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator"
    retained_copies = {normalize, iterator}
    tokens = re.compile(r"(?<![\w.])[\w]+(?:\.[\w]+)*")
    linked = {}
    retained = {}

    def resolve(name, source):
        while name not in source and "." in name:
            name = name.rsplit(".", 1)[0]
        return name if name in source else None

    def link(name, source):
        entry = (source is core, name)
        if entry in linked:
            return linked[entry]
        target = name.removeprefix(prefix)
        body = statement(source[name])
        original = statement(provider[target])
        symbol = "_root_." + prefix + target
        if body.startswith("axiom ") and not name.startswith(prefix) and target not in retained_copies:
            link_iterators({name: source[name]}, {name: provider[target]}, namespace, (name,))
        else:
            key = "ProductExtraction." + target
            if target in retained_copies:
                symbol = key
            linked[entry] = symbol
            copies = False

            def replace(match):
                nonlocal copies
                token = match[0]
                if token == name:
                    return key
                external = token.startswith("feelite.")
                book = core if external else source
                local = token.removeprefix("feelite.")
                dependency = resolve(local, book)
                if dependency is None:
                    return token
                if dependency == name:
                    replacement = key
                else:
                    replacement = link(dependency, book)
                    copies |= replacement.startswith("ProductExtraction.")
                return replacement + local[len(dependency):]

            checked = tokens.sub(replace, body)
            if target not in retained_copies:
                canonical = checked.replace(key, target).replace("_root_." + prefix, "")
                for copy in retained:
                    canonical = canonical.replace(copy, copy.removeprefix("ProductExtraction."))
                if canonical.split() != original.split():
                    raise ValueError(f"Different extracted product declaration: {name}")
            if copies or target in retained_copies or name == root:
                symbol = key
                retained[key] = checked
        linked[entry] = symbol
        return symbol

    extracted = link(root, blocks)
    blocks.update(retained)
    declaration = statement(blocks[root])
    signature = declaration.partition(":=")[0].rstrip()
    blocks[root] = signature + f""" := do
  let result ← {extracted} coreitertraitsiteratorIteratorT1ExactDecimalRefInst corecloneCloneInst operands
  ok (match result with
    | .Ok (.Narrow d) => .Ok (.Narrow ⟨d.coefficient, d.exponent, d.negative⟩)
    | .Ok (.Wide d) => .Ok (.Wide d)
    | .Err .Unrepresentable => .Err .Unrepresentable)"""


def dispatch(here, family):
    _, fragment, imports = DISPATCH[family]
    exact = source_path(here, "LinearExact.lean").read_text()
    ordering = source_path(here, "LinearOrdering.lean").read_text().split("namespace StackExtract\n", 1)[1]
    host = extracted_blocks(ordering.split("end StackExtract", 1)[0])
    exact_blocks = extracted_blocks(exact)
    clone = "number.Number.Insts.CoreCloneClone.clone"
    if not statement(exact_blocks[clone]).startswith(
            f"def {clone}\n  (self : feelite.number.Number) : Result feelite.number.Number"):
        raise ValueError("Unexpected exact evaluator Number clone")
    blocks = {clone: f"abbrev {clone} := LinearExactExtract.{clone}"}
    blocks.update(host)
    if family == "LinearScalar":
        arithmetic = source_path(here, "LinearArithmetic.lean").read_text().split("namespace StackExtract\n", 1)[1]
        blocks["eval.finish_negate"] = extracted_blocks(arithmetic.split("end StackExtract", 1)[0])[
            "eval.finish_negate"]
    values = extracted_blocks(operands(here))
    blocks["value.Kinds"] = values["value.Kinds"]
    blocks.update(extracted_blocks(source_path(here, "ScalarBuiltinCalls.lean").read_text()))
    if family != "LinearScalar":
        expression = import_module("prepare-expression")
        ordering = source_path(here, "LinearOrdering.lean").read_text()
        for key in ("value.ValueKind", "value.Value.kind", "value.Kinds.of", "value.Kinds.union"):
            body = expression.get(ordering, key)
            if key == "value.ValueKind":
                body = "@[discriminant isize]\n" + body
            blocks[key] = body
        blocks["value.Kinds.EMPTY"] = expression.get(source_path(here, "ContentCalls.lean").read_text(), "value.Kinds.EMPTY")
        blocks.update(extracted_blocks(source_path(here, f"{fragment}.lean").read_text()))
    if family == "LinearAggregate":
        link_product(here, blocks)
        prepare = "eval.builtin_aggregate.prepare_terms"
        blocks[prepare] = once(blocks[prepare],
            ":= RootCall.eval.builtin_aggregate.prepare_terms",
            ":= @RootCall.eval.builtin_aggregate.prepare_terms")
        width = "feelite_decnum.fixed_exact.sum.Alignment.width"
        code = statement(blocks[width])
        blocks[width] = rewritten(blocks[width], code, once(code,
            "let i2 ← feelite.feelite_decnum.decimal_limb.MAX_POWER10_SHIFT",
            "let i2 := feelite.feelite_decnum.decimal_limb.MAX_POWER10_SHIFT"))
        aggregate = "eval.builtin_aggregate.aggregate_sum"
        code = statement(blocks[aggregate])
        blocks[aggregate] = rewritten(blocks[aggregate], code, once(code,
            "coreitertraitsiteratorIteratorT1SharedANumberInst.map\n",
            "core.iter.traits.iterator.Iterator.map.default\n"
            "      coreitertraitsiteratorIteratorT1SharedANumberInst\n"))
        median = "eval.builtin_aggregate.median_pair"
        root = extracted_blocks(source_path(here, "RootCallers.lean").read_text())
        link_iterators(blocks, root, "RootCall", (
            "core.iter.traits.iterator.Iterator.map.default",
            "core.iter.adapters.map.Map.Insts.CoreCloneClone.clone",
            "core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next",
            "core.slice.iter.Iter.Insts.CoreCloneClone.clone",
        ))
        if "Slice value.Value" not in root[median]:
            raise ValueError("Unexpected extracted median input")
        for key, body in root.items():
            if key == median or key.startswith(median + "."):
                blocks[key] = re.sub(
                    r"(?<![\w.])(value\.Value|number\.Number|feelite_decnum\.fixed_exact\.normalized\.ExactDecimalRef|feelite_decnum\.fixed_exact\.median\.median_positions)(?![\w])",
                    lambda match: ("OperandCall." if match[0] == "value.Value"
                                   else "RootCall." if match[0].endswith(".median_positions")
                                   else "feelite.") + match[0],
                    body)
        old_clone = "LinearExtract." + clone
        evaluator = "eval.builtin_aggregate.evaluate"
        mode_output, = (key for key, body in blocks.items()
                        if key.startswith("eval.builtin_aggregate.mode.closure_2.") and old_clone in body)
        if blocks[evaluator].count(old_clone) != 3 or blocks[mode_output].count(old_clone) != 1:
            raise ValueError("Different aggregate number clone calls")
        for key in (evaluator, mode_output):
            blocks[key] = blocks[key].replace(old_clone, "LinearExactExtract." + clone)
    kinds = "value.Kinds"
    code = statement(blocks[kinds])
    if code != "def value.Kinds := Std.U8":
        raise ValueError("Different builtin kind mask representation")
    blocks[kinds] = blocks[kinds].removesuffix(code) + "@[reducible]\n" + code
    deref = "OutcomeCall.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref"
    input_source = source_path(here, "PrepareInputProbe.lean").read_text()
    key = deref.removeprefix("OutcomeCall.")
    arc = extracted_blocks(input_source)[key]
    arc = once(arc, "alloc.rcs.arc.Arc T", "OperandCall.alloc.rcs.arc.Arc T")
    roots = ["eval.eval_builtin_values", "alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone"]
    if family == "LinearScalar":
        roots.append("eval.finish_negate")
    selected = {}
    visiting = set()

    def visit(key):
        if key in selected or key in visiting:
            return
        visiting.add(key)
        block = blocks[key]
        code = statement(block)
        body = code[code.index(key) + len(key):]
        for word in re.findall(r"[\w]+(?:\.[\w]+)*", body):
            target = word.removeprefix("StackExtract.")
            while target not in blocks and "." in target:
                target = target.rsplit(".", 1)[0]
            if target != key and target in blocks:
                visit(target)
        visiting.remove(key)
        selected[key] = block

    for root in roots:
        visit(root)
    if any(not statement(blocks[key]).startswith("def ") for key in roots if "clone" not in key):
        raise ValueError("Opaque extracted call boundary")
    if family == "LinearCount":
        for key, body in host.items():
            if key in selected and " ".join(selected[key].split()) != " ".join(body.split()):
                raise ValueError("Different count and host library declaration: " + key)
            if key not in selected:
                selected[key] = body
    header = "\n".join("import " + module for module in ("BinaryCalls", *imports, "LinearExact"))
    options = ""
    if family in ("LinearAggregate", "LinearCount"):
        options += "set_option linter.unusedVariables false\n"
    if family == "LinearAggregate":
        options += "set_option linter.dupNamespace false\n"
    return (header + "\n\nopen Aeneas Aeneas.Std Result ControlFlow Error\n" + options +
            "noncomputable section\n\nnamespace OutcomeCall\n\n" + arc +
            "\n\nend OutcomeCall\n\nnamespace StackExtract\n\n" +
            "\n\n".join(selected.values()) + "\n\nend StackExtract\n")


def scalar(here):
    source = source_path(here, "ScalarCalls.lean").read_text()
    stubs = declarations(source)
    integer = "eval.numeric.integer_argument"
    for key, body in (
        ("eval.builtin_binding.check_numeric_arguments", source_path(here, "NumericBindingCalls.lean").read_text().rstrip()),
        (integer, extracted_blocks(source_path(here, "ScalarBuiltinCalls.lean").read_text())[integer]),
    ):
        if not statement(stubs[key]).startswith("axiom " + key) or key not in extracted_blocks(body):
            raise ValueError("Unexpected scalar argument binding: " + key)
        source = once(source, stubs[key], body)
    return source


def render(here):
    renderer = import_module("prepare-expression")
    return renderer.program_renderer(
        here, operand=operands(here), inputs=source_path(here, "OutcomeCalls.lean").read_text(),
        binary=source_path(here, "BinaryCalls.lean").read_text())
