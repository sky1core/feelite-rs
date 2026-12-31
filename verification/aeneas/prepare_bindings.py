# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
import re

from aeneas_declarations import declarations, statement


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError("Unexpected binding declaration: " + old[:90])
    return text.replace(old, new)


def qualify_collection_arc(source):
    field = "rows : alloc.rcs.arc.Arc (value.CollectionBacking T)"
    return once(source, field, "rows : _root_.feelite.alloc.rcs.arc.Arc (value.CollectionBacking T)")


def prepared_number_domain(path):
    source = path.read_text()
    arc = "alloc.rcs.arc.Arc"
    if decl(source, arc) != f"structure {arc} (T : Type) : Type where\n  val : T":
        raise ValueError("Unexpected prepared number domain Arc")
    return source


def typed_none(code, item):
    # Aeneas prints a constant None without the type that Lean needs.
    call = "core.option.Option.is_none none"
    if call not in code:
        raise ValueError("No constant None to annotate")
    return code.replace(call, f"core.option.Option.is_none (none : Option {item})")


def decl(text, key):
    start, = re.finditer(r"(?m)^(?:def|axiom|structure|inductive)\s+" + re.escape(key) + r"(?=\s)", text)
    return text[start.start():].split("\n\n", 1)[0].rstrip()


def require_same(left, right, keys):
    for key in keys:
        if decl(left, key).split() != decl(right, key).split():
            raise ValueError("Binding inputs disagree: " + key)


def check_comparison_kernel(here, domain):
    kernel = declarations(source_path(here, "NumberProbe.lean").read_text())
    library = {key for key, block in kernel.items() if statement(block).startswith("axiom ")}
    map_or = "core.option.Option.map_or"
    if library != {"Shared0A.Insts.CoreCmpOrd.cmp", "core.iter.traits.iterator.Iterator.cmp.default",
                   "core.num.I64.abs_diff", "core.num.U64.carrying_mul_add", "core.slice.Slice.first_mut",
                   "alloc.rcs.arc.Arc", "alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref",
                   "core.iter.traits.iterator.Iterator.rposition.default", map_or}:
        raise ValueError(f"Unexpected numeric comparison dependencies: {sorted(library)}")
    for key, declaration in kernel.items():
        linked = domain[key]
        if key == map_or:
            opaque = statement(declaration)
            definition = (
                opaque.replace("axiom ", "def ", 1).replace(
                    "core.ops.function.FnOnce F T U) :\n  Option T → U → F → Result U",
                    "core.ops.function.FnOnce F T U) (self : Option T) (default : U) (f : F) :\n"
                    "  Result U\n  := do\n  match self with\n  | none => ok default\n"
                    "  | some t => opsfunctionFnOnceFTupleTUInst.call_once f t")
            )
            declaration = declaration.removesuffix(opaque) + definition
        if key == "Shared0A.Insts.CoreCmpOrd":
            extra = "  max := core.cmp.Ord.max.trait_default (Shared0A.Insts.CoreCmpOrd OrdInst)\n"
            if linked.count(extra) != 1:
                raise ValueError("Unexpected shared Ord instance")
            linked = linked.replace(extra, "")
        if key == "core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator":
            extra = ("  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default\n"
                     "    (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator\n"
                     "    traitsdouble_endedDoubleEndedIteratorInst)\n")
            if linked.count(extra) != 1:
                raise ValueError("Unexpected reverse iterator instance")
            linked = linked.replace(extra, "")
        if linked != declaration:
            raise ValueError(f"Numeric comparison extraction differs: {key}")

def operands(here):
    source = source_path(here, "OperandCalls.lean").read_text()
    binding = source_path(here, "PrepareInputProbe.lean").read_text()
    core = source_path(here, "NumberDomainProbe.lean").read_text()
    publish = source_path(here, "PublicationProbe.lean").read_text()
    require_same(binding, core, ("number.Number", "number.render_segments.DigitDomain",
                                "feelite_decnum.Uint256", "feelite_decnum.fixed_exact.normalized.FixedExactDecimal"))
    arc = "alloc.rcs.arc.Arc"
    if (" ".join(decl(binding, arc).split()) != f"structure {arc} (T : Type) : Type where val : T"
            or decl(core, arc) != f"axiom {arc} (T : Type _) : Type"):
        raise ValueError("Unexpected extracted Arc declarations")
    if source.splitlines().count(f"abbrev {arc} := feelite.{arc}") != 1:
        raise ValueError("Unexpected operand Arc alias")
    require_same(binding, source, ("value.CollectionBacking", "value.Collection",
                                   "value.FunctionValue", "value.Value"))
    layout = ("value.Kinds", "value.LayoutUse", "value.ValueLayout")
    require_same(binding, publish, layout)
    body = "\n\n".join(decl(binding, key) for key in layout)
    body = once(body, "number.render_segments.DigitDomain", "feelite.number.render_segments.DigitDomain")
    start = source.index("/-- [feelite::value::Entry]")
    end = source.index("/-- [feelite::value::CollectionBacking]")
    for key in ("value.Entry", "value.ValueLayout"):
        if decl(source[start:end], key) != f"axiom {key} : Type":
            raise ValueError("Expected opaque operand " + key)
    source = source[:start] + body + "\n\n" + source[end:]
    entry = decl(binding, "value.Entry")
    if entry != "inductive value.Entry where\n| mk : alloc.rcs.arc.Arc Str → value.Value → value.Entry":
        raise ValueError("Unexpected entry fields")
    start = source.index("/-- [feelite::value::Value]")
    end = source.index("/-- [feelite::value::{feelite::value::Value}::as_number]")
    linked = source[:start] + "mutual\n\n" + source[start:end] + entry + "\n\nend\n\n" + source[end:]
    return qualify_collection_arc(linked)


def bindings(here, direct, *, host_module=None):
    source = source_path(here, "PrepareInputProbe.lean").read_text()
    program = source_path(here, "ProgramInputs.lean").read_text()
    core = source_path(here, "NumberDomainProbe.lean").read_text()
    shared = ("std.collections.hash.map.HashMap",
              "environment.EnvironmentIdentity", "environment.EvaluationLimits",
              "environment.Environment", "environment.PreparedInputData",
              "environment.PreparedInput", "host_shapes.Shape", "host_callbacks.ValidHostFunction",
              "alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref", "feelite_decnum.DecimalScale")
    require_same(source, program, shared + ("core.hash.BuildHasherDefault", "slot_map.SlotHasher"))
    require_same(source, direct, ("Str.Insts.CoreCmpOrd.cmp",))
    decimal = "feelite_decnum.fixed_exact.normalized.FixedExactDecimal"
    require_same(source, core, ("environment.DivisionMode", "feelite_decnum.DecimalScale", decimal))
    builder = "core.hash.BuildHasherDefault.Insts.CoreHashBuildHasher"
    hashes = "slot_map.SlotHasher.Insts.CoreHashHasher"
    default = "slot_map.SlotHasher.Insts.CoreDefaultDefault"
    if host_module is not None:
        host = source_path(here, host_module + ".lean").read_text()
        require_same(source, host, ("core.hash.BuildHasher", "Usize.Insts.CoreHashHash.hash", "Usize.Insts.CoreHashHash"))
        budget = re.compile(r"(?<![\w.])(core\.hash\.BuildHasherDefault|slot_map\.SlotHasher)(?![\w.])")
        for key in (builder, builder + ".build_hasher", hashes, hashes + ".finish", hashes + ".write",
                    default, default + ".default"):
            if budget.sub(r"PowerBudgetExtract.\1", decl(source, key)).split() != decl(host, key).split():
                raise ValueError("Slot hasher differs: " + key)
    arc = "alloc.rcs.arc.Arc"
    deref = arc + ".Insts.CoreOpsDerefDeref.deref"
    if decl(core, arc) != "axiom alloc.rcs.arc.Arc (T : Type _) : Type":
        raise ValueError("Expected an opaque environment Arc")
    shape = once(decl(source, deref), ": alloc.rcs.arc.Arc T", ": OperandCall.alloc.rcs.arc.Arc T")
    if shape.split() != decl(direct, deref).split():
        raise ValueError("Value layout dereference signature")
    for key in (arc, "environment.DivisionMode"):
        if program.splitlines().count(f"abbrev {key} := feelite.{key}") != 1:
            raise ValueError("Program input alias differs: " + key)

    def alias(key, target):
        nonlocal source
        code = decl(source, key)
        end = source.index(code) + len(code)
        start = source.rindex("\n\n", 0, end - len(code)) + 2
        link = f"abbrev {key} := {target}.{key}"
        if key.endswith(".deref"):
            link = f"abbrev {key} {{T : Type _}} := @{target}.{key} T"
        source = once(source, source[start:end], link)

    def region(start, finish, body):
        nonlocal source
        first = source.index(start)
        last = source.index(finish, first + len(start))
        source = source[:first] + body + "\n\n" + source[last:]

    imports = "import ProgramInputs\nimport DirectCalls"
    if host_module is not None:
        imports += "\nimport " + host_module
    source = once(source, "module\npublic import Aeneas\n@[expose] public section", imports)
    for key in shared:
        alias(key, "ProgramExtract")
    alias("alloc.rcs.arc.Arc", "ProgramExtract")
    alias("environment.DivisionMode", "feelite")
    alias(decimal, "feelite")
    alias("Str.Insts.CoreCmpOrd.cmp", "BinaryExtract")
    if host_module is None:
        alias("core.hash.BuildHasherDefault", "ProgramExtract")
    else:
        region("/-- Trait declaration: [core::hash::BuildHasher]",
           "/-- [core::hash::{impl core::clone::Clone for core::hash::BuildHasherDefault<H>}::clone]",
           "\n\n".join(["abbrev core.hash.BuildHasher := StackExtract.core.hash.BuildHasher",
                        "abbrev core.hash.BuildHasherDefault := ProgramExtract.core.hash.BuildHasherDefault",
                        f"abbrev {builder} {{H : Type _}} := @StackExtract.{builder} H"]))
        region("/-- [core::hash::impls::{impl core::hash::Hash for usize}::hash]", "/-- [core::result::",
               "abbrev Usize.Insts.CoreHashHash := StackExtract.Usize.Insts.CoreHashHash")
    enums = ("number.Repr", "number.NarrowFlags", "number.render_segments.DigitDomain")
    number_types = ("number.Number", "number.NarrowNumber", "number.WideNumber", *enums)
    require_same(source, core, number_types)
    number_aliases = [f"abbrev {key} := feelite.{key}" for key in number_types]
    for key in enums:
        cases = " ".join(re.findall(r"(?m)^\| (\w+) :", decl(source, key)))
        if not cases:
            raise ValueError("Missing number variants: " + key)
        number_aliases.append(f"namespace {key}\nexport feelite.{key} ({cases})\nend {key}")
    region("/-- [feelite::value::Kinds]", "/-- [feelite::slot_map::SlotHasher]",
           "\n\n".join(f"abbrev value.{key} := OperandCall.value.{key}" for key in
                       ("LayoutUse", "Kinds", "ValueLayout", "Collection", "FunctionValue", "Value", "Entry")) +
           "\n\nnamespace value.Value\nexport OperandCall.value.Value (Null String Number Boolean List Context Function)\n"
           "end value.Value\n\n" + "\n\n".join(number_aliases))
    if host_module is None:
        alias("slot_map.SlotHasher", "ProgramExtract")
    else:
        region("/-- [feelite::slot_map::SlotHasher]", "/-- [feelite::value::{feelite::value::Kinds}::EMPTY]",
           "\n\n".join(["abbrev slot_map.SlotHasher := ProgramExtract.slot_map.SlotHasher",
                        f"abbrev {hashes} := StackExtract.{hashes}",
                        f"abbrev {default} := StackExtract.{default}"]))
    for key in ("value.Value.layout", "value.Collection.layout"):
        code = decl(source, key)
        source = once(source, code, once(code, deref, "BinaryExtract." + deref))
    return source


if __name__ == "__main__":
    from pathlib import Path
    import sys

    here, out = map(Path, sys.argv[1:])
    for name in ("OperandCalls.lean", "PublicationProbe.lean"):
        (out / name).write_text(qualify_collection_arc(source_path(here, name).read_text()))
    iteration = source_path(here, "IterationProbe.lean").read_text()
    if re.search(r"\bread_discriminant\b", iteration):
        raise ValueError("Unexpected discriminant read in the iteration probe")
    failure = "inductive eval.failure.EvaluationFailure where\n"
    iteration = once(iteration, "@[discriminant isize]\n" + failure, failure)
    cow = '@[rust_type "alloc::borrow::Cow"]\ninductive alloc.borrow.Cow'
    iteration = once(iteration, cow.replace("@[", "@[discriminant isize, ", 1), cow)
    (out / "IterationProbe.lean").write_text(iteration)
