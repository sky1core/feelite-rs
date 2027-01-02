# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
from importlib import import_module
import re
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, copied, declarations, recorded, rewritten, statement
from linear_evaluation import RUN, answers
from prepare_bindings import decl, operands, once, qualify_collection_arc


def compact(source):
    return " ".join(source.split())


def declaration(source, key):
    return decl(source, key).removesuffix("\nend")


def definition(source, key):
    return recorded(source, declaration(source, key))


def last_mut_definition(source):
    last = "core.slice.Slice.last_mut"
    stub = declaration(source, last)
    if compact(stub) != f"axiom {last} {{T : Type _}} : Slice T → Result ((Option T) × (Option T → Slice T))":
        raise ValueError("Different last_mut signature")
    return once(source, definition(source, last), f"""def {last} {{T : Type _}} (slice : Slice T) :
    Result (Option T × (Option T → Slice T)) :=
  match slice.val.getLast? with
  | none => ok (none, fun _ => slice)
  | some value => ok (some value, fun replacement =>
      slice.setAtNat (slice.length - 1) (replacement.getD value))""")


def take_definition(source):
    take = "core.mem.take"
    stub = declaration(source, take)
    parameters = "{T : Type _} (defaultDefaultInst : core.default.Default T)"
    if ('Name pattern: [core::mem::take]' not in definition(source, take)
            or compact(stub) != f"axiom {take} {parameters} : T → Result (T × T)"):
        raise ValueError("Different mem::take signature")
    return once(source, definition(source, take), f"""def {take}
  {parameters} (dest : T) :
  Result (T × T)
  := do
  let src ← defaultDefaultInst.default
  ok (dest, src)""")


def empty_vector_definitions(source):
    default = "alloc.vec.Vec.Insts.CoreDefaultDefault.default"
    stub = declaration(source, default)
    pattern = "alloc::vec::{core::default::Default<alloc::vec::Vec<@T>>}::default"
    if (f"Name pattern: [{pattern}]" not in definition(source, default)
            or compact(stub) != f"axiom {default} (T : Type _) : Result (alloc.vec.Vec T)"):
        raise ValueError("Unexpected Vec default signature")
    source = once(source, definition(source, default), stub.replace("axiom ", "def ", 1) +
                  " := ok (alloc.vec.Vec.new T)")
    clear = "alloc.vec.Vec.clear"
    stub = declaration(source, clear)
    if ("Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::clear]" not in definition(source, clear)
            or compact(stub) != f"axiom {clear} {{T : Type _}} (A : Type _) : "
                                "alloc.vec.Vec T → Result (alloc.vec.Vec T)"):
        raise ValueError("Unexpected Vec clear signature")
    return once(source, definition(source, clear), f"""def {clear}
  {{T : Type _}} (A : Type _) (_ : alloc.vec.Vec T) : Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)""")


def answer_definitions(source):
    return once(source, "end LinearExtract\n", answers(declaration(source, RUN)) + "\n\nend LinearExtract\n")


def exact_dependencies(source):
    clone = "core.result.Result.Insts.CoreCloneClone.clone"
    if re.search(r"(?<![.\w])" + re.escape(clone) + r"(?![.\w])", source):
        raise ValueError("Unexpected Result clone dependency in the exact evaluator")
    fmt = "core.num.error.TryFromIntError.Insts.CoreFmtDebug"
    for callee in ("eval.linear.append", "eval.linear.Lower.pc"):
        body = declaration(source, callee)
        source = once(source, body, once(body, "core.result.Result.expect " + fmt,
                                         "core.result.Result.expect core.fmt.DebugUnit"))
    return source


def number_clone(source, numbers):
    instance = "alloc.rcs.arc.Arc.Insts.CoreCloneClone"
    allocator = "alloc.alloc.Global.Insts.CoreAllocAllocatorClone"
    for key in (instance, instance + ".clone", allocator, "core.alloc.AllocatorClone"):
        if compact(declaration(source, key)) != compact(declaration(numbers, key)):
            raise ValueError("Different numeric Arc clone dependency: " + key)
    key = "number.Number.Insts.CoreCloneClone.clone"
    body = declaration(source, key)
    linked = once(body, instance + " number.WideNumber", "feelite." + instance + " number.WideNumber")
    linked = once(linked, allocator + ") self", "feelite." + allocator + ") self")
    return once(source, body, linked)


def call_dependencies(source, here, family):
    boundaries = import_module("prepare-call-boundaries")
    if family in boundaries.DISPATCH:
        module, _, _ = boundaries.DISPATCH[family]
        dispatch = boundaries.dispatch(here, family)
        key = "eval.BuiltinArguments"
        local = declaration(source, key)
        shared = declaration(dispatch, key)
        if compact(local) != compact(shared.replace("kinds : value.Kinds", "kinds : OperandCall.value.Kinds")):
            raise ValueError("Different linear builtin argument fields")
        source = once(source, definition(source, key), f"abbrev {key} := StackExtract.{key}")
        key = "eval.eval_builtin_values"
        local = declaration(source, key)
        shared = declaration(dispatch, key)
        signature = arrow_type(key, local)
        expected = arrow_type(key, shared).replace("OutcomeCall.alloc.rcs.arc.Arc", "OperandCall.alloc.rcs.arc.Arc")
        if signature != expected:
            raise ValueError(f"Different linear builtin dispatch signature: {signature} != {expected}")
        source = once(source, definition(source, key), f"abbrev {key} := StackExtract.{key}")
        allocator = "core.alloc.AllocatorClone"
        if compact(declaration(source, allocator)) != compact(declaration(dispatch, allocator)):
            raise ValueError("Different call name allocator")
        source = once(source, definition(source, allocator) + "\n\n", "")
        source = re.sub(r"(?<![.\w])" + re.escape(allocator) + r"\b",
                        "StackExtract." + allocator, source)
        for key, namespace, args in (
            ("alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone", "StackExtract", "T A coreallocAllocatorCloneInst"),
            ("alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref", "OutcomeCall", "T A"),
        ):
            stub = declaration(source, key)
            if compact(stub) != compact(declaration(dispatch, key).replace(allocator, "StackExtract." + allocator)):
                raise ValueError("Different call name operation: " + key)
            source = once(source, definition(source, key),
                          stub.replace("axiom ", "abbrev ", 1) + f" := @{namespace}.{key} {args}")
        if family == "LinearCount":
            for key, target in (("eval.eval_host", "eval.eval_host"),
                                ("alloc.alloc.Global.Insts.CoreAllocAllocatorClone",
                                 "Global.Insts.CoreAllocAllocatorClone")):
                stub = declaration(source, key)
                shared = declaration(dispatch, target)
                if key == "eval.eval_host":
                    expected = f"axiom {key} : {arrow_type(target, shared.replace('«name»', 'name'))}"
                else:
                    expected = shared.replace(target, key, 1).replace(
                        "core.alloc.AllocatorClone", "StackExtract.core.alloc.AllocatorClone")
                if compact(stub) != compact(expected):
                    raise ValueError(f"Different count Input dependency: {stub} != {expected}")
                source = once(source, definition(source, key) + "\n\n", "")
                source = re.sub(r"(?<![.\w])" + re.escape(key) + r"(?![.\w])",
                                "StackExtract." + target, source)
        return once(source, "import DirectCalls", f"import {module}")
    if family == "LinearStringNamed":
        key = "core.option.Option.as_deref"
        shared = declaration(source, key)
        if not shared.startswith("axiom " + key):
            raise ValueError("Different Option::as_deref signature in named lowering")
        shared = copied(source, key, shared)
        source = once(source, definition(source, key) + "\n\n", "")
        source = re.sub(r"(?<![.\w])" + re.escape(key) + r"(?![.\w])",
                        "StackExtract." + key, source)
        source = once(source, "namespace LinearExtract\n",
                      "namespace StackExtract\n\n" + shared + "\n\nend StackExtract\n\n"
                      "namespace LinearExtract\n")
    if family in ("LinearString", "LinearStringNamed"):
        return once(source, "import DirectCalls", "import BinaryCalls\nimport RenderCalls")
    return source


def named_placement_dependencies(source):
    blocks = declarations(source)
    placement = "eval.source_eval.Machine.place_named"
    closure = placement + ".closure.Insts."
    mut = closure + "CoreOpsFunctionFnMutTupleMut2ValueValue"
    call_once = closure + "CoreOpsFunctionFnOnceTupleMut2ValueValue"
    iterator = "core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT"
    mapped = "core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator"
    map_default = "core.iter.traits.iterator.Iterator.map.default"
    callback = compact(statement(blocks[mut + ".call_mut"]))
    if not callback.endswith("let (v, tupled_args1) := core.mem.replace tupled_args OperandCall.value.Value.Null ok (v, (), tupled_args1)"):
        raise ValueError("Unexpected named placement closure")
    if not compact(statement(blocks[map_default])).endswith("ok { iter := self, f }"):
        raise ValueError("Unexpected mapping adapter constructor")
    body = statement(blocks[placement])
    map_call = f"""{map_default}
      {mut}
      im ()"""
    collect_call = f"""core.iter.traits.iterator.Iterator.collect.default
      ({mapped}
      ({iterator}
      OperandCall.value.Value)
      {mut})
      (core.iter.traits.collect.FromIteratorVec OperandCall.value.Value) {{ m with f := () }}"""
    linked = once(body, map_call, "Feelite.NamedPlacementIter.map im ()")
    linked = once(linked, collect_call,
                  f"Feelite.NamedPlacementIter.collect {mut}.call_mut {{ m with f := () }}")
    source = once(source, blocks[placement], rewritten(blocks[placement], body, linked))
    for key in (mapped + ".next", mapped, iterator, mut, call_once):
        source = once(source, blocks[key] + "\n\n", "")
    for key in (mapped + ".next", mapped, iterator, mut, call_once):
        if re.search(r"(?<![.\w])" + re.escape(key) + r"(?![.\w])", source):
            raise ValueError("Unexpected remaining incompatible generic iterator reference: " + key)
    box_iter = "SharedABoxSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter"
    box_stub = compact(statement(blocks[box_iter]))
    if box_stub != f"axiom {box_iter} {{T : Type _}} (A : Type _) : Slice T → Result (core.slice.iter.Iter T)":
        raise ValueError("Unexpected boxed slice iterator signature")
    source = once(source, blocks[box_iter], f"""def {box_iter}
  {{T : Type _}} (_A : Type _) (s : Slice T) : Result (core.slice.iter.Iter T) :=
  core.slice.Slice.iter s""")
    return once(source, "import RenderCalls\n", "import RenderCalls\nimport NamedPlacementIter\n")


def ordering_dependencies(source, host_source, here):
    host = declarations(host_source)
    roots = ("core.alloc.AllocatorClone", "core.hash.BuildHasher", "Usize.Insts.CoreHashHash",
             "core.option.Option.ok_or_else", "core.option.Option.and_then",
             "core.option.OptionShared0T.cloned", "std.collections.hash.map.HashMap.get",
             "core.hash.BuildHasherDefault.Insts", "slot_map.SlotHasher.Insts",
             "alloc.alloc.Global.Insts.CoreAllocAllocatorClone",
             "alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone", "value.Collection.Insts.CoreCloneClone",
             "value.FunctionValue.Insts.CoreCloneClone", "value.Value.Insts.CoreCloneClone",
             "eval.eval_host")
    # Keep the host lookup and its library operations in the existing proof namespace.
    renamed = {
        "alloc.alloc.Global.Insts.CoreAllocAllocatorClone": "Global.Insts.CoreAllocAllocatorClone",
        "std.collections.hash.map.HashMap": "PowerBudgetExtract.std.collections.hash.map.HashMap",
        "core.hash.BuildHasherDefault": "PowerBudgetExtract.core.hash.BuildHasherDefault",
        "slot_map.SlotHasher": "PowerBudgetExtract.slot_map.SlotHasher",
        "eval.state.Evaluation": "PowerBudgetExtract.eval.state.Evaluation",
        "alloc.rcs.arc.Arc": "OperandCall.alloc.rcs.arc.Arc",
        "number.Number.Insts.CoreCloneClone.clone": "LinearExactExtract.number.Number.Insts.CoreCloneClone.clone",
    }
    for key in ("value.Value", "value.Collection", "value.FunctionValue"):
        renamed[key] = "OperandCall." + key
    for key in ("diagnostic.Span", "diagnostic.Diagnostic.new", "diagnostic.Diagnostic.at_operation",
                "eval.failure.semantic_stop", "eval.failure.EvaluationFailure",
                "alloc.string.String.Insts.CoreConvertFromShared0Str"):
        renamed[key] = "feelite." + key

    for ctor in ("Null", "String", "Number", "Boolean", "List", "Context", "Function"):
        renamed["value.Value." + ctor] = "OperandCall.value.Value." + ctor

    def qualify(code, names):
        pattern = r"(?<![.\w])(" + "|".join(re.escape(key) for key in sorted(names, key=len, reverse=True)) + r")(?![.\w])"
        return re.sub(pattern, lambda match: names[match[0]], code)

    blocks = []
    for key, block in host.items():
        if not any(key == root or key.startswith(root + ".") for root in roots):
            continue
        if key.startswith("eval.eval_host") and not statement(block).startswith(("def ", "def\n")):
            raise ValueError("Missing extracted host lookup body " + key)
        blocks.append(copied(host_source, key, qualify(statement(block), renamed)))

    linked = "\n\n".join(blocks)
    names = {}
    for key in ("core.alloc.AllocatorClone", "alloc.alloc.Global.Insts.CoreAllocAllocatorClone",
                "alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone", "eval.eval_host"):
        if key == "eval.eval_host":
            signature = compact(declaration(source, key)).split(" : ", 1)[1]
            if signature != compact(arrow_type(key, declaration(linked, key).replace("«name»", "name"))):
                raise ValueError("Different linear input call signature")
        else:
            target = renamed.get(key, key)
            expected = declaration(linked, target).replace(target, key, 1)
            if compact(declaration(source, key)) != compact(expected):
                raise ValueError("Different linear input library operation " + key)
        names[key] = "StackExtract." + renamed.get(key, key)
        source = once(source, definition(source, key) + "\n\n", "")

    deref = "alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref"
    expected = declaration(source_path(here, "PrepareInputProbe.lean").read_text(), deref)
    expected = expected.replace("alloc.rcs.arc.Arc T", "OperandCall.alloc.rcs.arc.Arc T")
    actual = declaration(source, deref)
    if compact(actual) != compact(expected):
        raise ValueError("Different extracted name dereference")
    actual = copied(source, deref, actual)
    source = once(source, definition(source, deref) + "\n\n", "")
    names[deref] = "OutcomeCall." + deref
    source = qualify(source, names)
    source = once(source, "import OutcomeCalls\n", "import LinearExact\n")
    return once(source, "namespace LinearExtract\n",
                "namespace OutcomeCall\n\n" + actual + "\n\nend OutcomeCall\n\n"
                "namespace StackExtract\n\n" + linked + "\n\nend StackExtract\n\n"
                "namespace LinearExtract\n")


def collection_layout(collection):
    layout = import_module("link-collection-index").LAYOUT
    keys = re.findall(r"(?m)^(?:def|axiom|structure|inductive)(?:\n  | )(\S+)", collection)
    blocks = [(key, declaration(collection, key)) for key in keys if key in layout]
    blocks = [copied(collection, key, ("@[discriminant isize]\n" + block)
                     if block.startswith("inductive value.ValueKind ") else block) for key, block in blocks]
    return once("\n\n".join(blocks), "core.result.Result.err r",
                "PublicationExtract.core.result.Result.err r")


def index_dependencies(source, here):
    ordering = source_path(here, "LinearOrdering.lean").read_text()
    stack = source_path(here, "CollectionIndexCalls.lean").read_text()
    numbers = source_path(here, "NumberDomainProbe.lean").read_text()
    binary = source_path(here, "BinaryCalls.lean").read_text()
    names = {}
    imports = []

    def share(key, target, reference, *, body=False, declaration_key=None):
        nonlocal source
        actual = declaration(source, key)
        other = declaration(reference, declaration_key or key)
        head = other.replace(declaration_key or key, key, 1)
        if body:
            if compact(actual) != f"axiom {key} : {compact(arrow_type(key, head.replace('«name»', 'name')))}":
                raise ValueError("Different index callee signature " + key)
        elif compact(actual) != compact(head):
            raise ValueError("Different index library declaration " + key)
        names[key] = target
        source = once(source, definition(source, key) + "\n\n", "")

    allocator = "core.alloc.AllocatorClone"
    source = once(source, definition(source, allocator) + "\n\n", "")
    names[allocator] = "StackExtract." + allocator
    global_ = "alloc.alloc.Global.Insts.CoreAllocAllocatorClone"
    share(global_, "StackExtract.Global.Insts.CoreAllocAllocatorClone", ordering,
          declaration_key="Global.Insts.CoreAllocAllocatorClone")
    clone = "alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone"
    share(clone, "StackExtract." + clone, ordering)
    deref = "alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref"
    share(deref, "OutcomeCall." + deref, ordering)
    host = "eval.eval_host"
    share(host, "StackExtract." + host, ordering, body=True)
    pop = "alloc.vec.Vec.pop"
    imports.append(copied(source, pop, declaration(source, pop)))
    names[pop] = "StackExtract." + pop
    source = once(source, definition(source, pop) + "\n\n", "")

    for key in ("core.num.I64.unsigned_abs", "core.result.Result.ok"):
        share(key, "feelite." + key, numbers)
    for key, ref, target, args, arrow in (
            ("core.option.Option.and_then", ordering, "StackExtract",
             "(self : Option T) (f : F) : Result (Option U)", ": Option T → F → Result (Option U)"),
            ("core.option.Option.map_or", numbers, "feelite",
             "(self : Option T) (default : U) (f : F) : Result U", ": Option T → U → F → Result U")):
        old = declaration(ref, key)
        actual = declaration(source, key)
        expected = once(compact(old.partition(":=")[0]), args, arrow).replace("def ", "axiom ", 1)
        if compact(actual) not in (expected, compact(old)):
            raise ValueError("Different index option operation " + key)
        source = once(source, definition(source, key) + "\n\n", "")
        names[key] = target + "." + key

    for key in ("Usize.Insts.CoreConvertTryFromI64TryFromIntError.try_from",
                "Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from"):
        imports.append(copied(source, key, declaration(source, key)))
        names[key] = "StackExtract." + key
        source = once(source, definition(source, key) + "\n\n", "")

    slice_ = "value.Collection.as_slice"
    actual = declaration(source, slice_)
    expected = declaration(stack, slice_)
    if compact(actual) != compact(expected.partition(" := ")[0].replace(
            "def ", "axiom ", 1).replace("(self : OperandCall.value.Collection T) :",
                                          ": OperandCall.value.Collection T →")):
        raise ValueError("Different index collection slice signature")
    source = once(source, definition(source, slice_) + "\n\n", "")
    names[slice_] = "StackExtract." + slice_
    imports.append(copied(stack, slice_, expected))
    if not declaration(binary, deref).startswith("axiom " + deref):
        raise ValueError("Missing shared backing dereference")

    size = "iteration.iteration_output.Size"
    limit = "value.DepthLimit"
    if compact(declaration(source, size)) != compact(declaration(stack, size)):
        raise ValueError("Different index size state representation")
    imports.append(copied(stack, size, declaration(stack, size)))
    share(size, "StackExtract." + size, stack)
    if compact(declaration(source, limit)) != f"axiom {limit} : Type":
        raise ValueError("Different index size error type")
    source = once(source, definition(source, limit) + "\n\n", "")
    names[limit] = "StackExtract." + limit

    imports.append("abbrev value.Kinds := OperandCall.value.Kinds")
    imports.append("local instance : HOr value.Kinds value.Kinds value.Kinds := inferInstanceAs (HOr U8 U8 U8)")
    imports.append("abbrev core.option.Option.map_or := @feelite.core.option.Option.map_or")
    for key in ("core.option.Option.or", "core.str.Str.len",
                "Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0StrUsize.call_once",
                "Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0StrUsize", "alloc.rcs.arc.Arc.new"):
        imports.append(copied(stack, key, declaration(stack, key)))
    imports.append(collection_layout(stack))

    for key in ("value.ValueLayout.empty", size + ".check_value", "eval.collection_depth_limit"):
        stub = declaration(source, key)
        if not stub.startswith("axiom " + key + "\n") and not stub.startswith("axiom " + key + " "):
            raise ValueError("Expected opaque index collection function " + key)
        signature = stub.removeprefix("axiom " + key)
        params, = re.findall(r"^(\s*(?:\{[^}]+\}\s*)*):", signature)
        arguments = re.findall(r"\{(\w+)\s*:", params)
        target = "StackExtract." + key
        source = once(source, definition(source, key), f"abbrev {key}{signature} := @{target}" +
                      "".join(" " + arg for arg in arguments))
        if key == "eval.collection_depth_limit":
            imports.append(copied(stack, key, declaration(stack, key)))
    source = last_mut_definition(source)
    residual = "core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual"
    body = declaration(source, residual)
    assume = "core.intrinsics.assume"
    replaced = once(body, f"""  let i := read_discriminant o
  {assume} (i = 0#isize)
  ok none""", """  match o with
  | none => ok none
  | some impossible => nomatch impossible""")
    record = definition(source, residual)
    source = once(source, record, rewritten(record, body, replaced))
    source = once(source, definition(source, assume) + "\n\n", "")
    if re.search(r"(?<![.\w])" + re.escape(assume) + r"(?![.\w])", source):
        raise ValueError("Unexpected use of the Option<Never> discriminant assumption")
    pattern = r"(?<![.\w])(" + "|".join(re.escape(key) for key in sorted(names, key=len, reverse=True)) + r")(?![.\w])"
    source = re.sub(pattern, lambda match: names[match[0]], source)
    source = once(source, "import OutcomeCalls\n", "import LinearOrdering\nimport NumberPublication\n")
    return once(source, "namespace LinearExtract\n", "namespace StackExtract\n\n"
                + "\n\n".join(imports) + "\n\nend StackExtract\n\nnamespace LinearExtract\n")


def interval_dependencies(source, here):
    legacy = source_path(here, "CollectionIndexCalls.lean").read_text()
    size = "iteration.iteration_output.Size"
    limit = "value.DepthLimit"
    layout = "value.ValueLayout.empty"
    blocks = [copied(legacy, size, declaration(legacy, size)), "abbrev value.Kinds := OperandCall.value.Kinds",
              "local instance : HOr value.Kinds value.Kinds value.Kinds := inferInstanceAs (HOr U8 U8 U8)"]
    blocks.append(copied(source, "alloc.vec.Vec.pop", declaration(source, "alloc.vec.Vec.pop")))
    for key in ("core.option.Option.Insts.CoreOpsTry_traitTry.branch",
                "core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual",
                "core.option.Option.or", "core.str.Str.len",
                "Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0StrUsize", "alloc.rcs.arc.Arc.new"):
        reference = legacy if key in (
            "core.option.Option.or", "core.str.Str.len",
            "Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0StrUsize", "alloc.rcs.arc.Arc.new") else source
        for candidate in re.findall(r"(?m)^(?:def|axiom)(?:\n  | )(\S+)", reference):
            if candidate == key or candidate.startswith(key + "."):
                blocks.append(copied(reference, candidate, declaration(reference, candidate)))
    blocks.append(collection_layout(legacy))
    blocks.extend(copied(legacy, key, declaration(legacy, key)) for key in (
        "eval.collection_depth_limit", "value.Collection.with_layout", "value.Collection.as_slice"))

    def alias(key, target):
        nonlocal source
        decl = declaration(source, key)
        if decl.startswith("axiom"):
            prefix, name, signature = re.split(r"(\b" + re.escape(key) + r"\b)", decl, maxsplit=1)
            if prefix.strip() != "axiom" or not signature.strip():
                raise ValueError("Unexpected interval declaration: " + key)
            params = re.match(r"(\s*(?:[({][^)}]+[)}]\s*)*):", signature)
            if params is None:
                raise ValueError("Cannot identify interval parameters: " + key)
            arguments = re.findall(r"[({](\w+)\s*:", params[1])
            replacement = "abbrev " + name + signature + " := @" + target
            if arguments:
                replacement += " " + " ".join(arguments)
        elif key == size and compact(decl) == compact(declaration(legacy, key)):
            replacement = "abbrev " + key + " := " + target
        else:
            raise ValueError("Unexpected interval declaration: " + key)
        source = once(source, definition(source, key), replacement)

    alias(size, "StackExtract." + size)
    alias(limit, "StackExtract." + limit)
    for key in (layout, size + ".check_value", "eval.collection_depth_limit",
                "value.ValueLayout.check_depth", "value.Collection.with_layout",
                "value.Collection.as_slice", "alloc.vec.Vec.pop",
                "core.option.Option.Insts.CoreOpsTry_traitTry.branch",
                "core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual",
                "core.option.OptionShared0T.cloned", "eval.eval_host",
                "alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone"):
        alias(key, "StackExtract." + key)
    source = last_mut_definition(source)
    allocator = "alloc.alloc.Global.Insts.CoreAllocAllocatorClone"
    source = once(source, definition(source, allocator),
                  "abbrev " + allocator + " := StackExtract.Global.Insts.CoreAllocAllocatorClone")
    allocator_type = "core.alloc.AllocatorClone"
    source = once(source, definition(source, allocator_type),
                  "abbrev " + allocator_type + " := StackExtract." + allocator_type)
    arc = "alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref"
    alias(arc, "OutcomeCall." + arc)
    source = once(source, "import OutcomeCalls\n", "import LinearOrdering\nimport NumberPublication\n")
    return once(source, "namespace LinearExtract\n",
                "namespace StackExtract\n\n" + "\n\n".join(blocks) +
                "\n\nend StackExtract\n\nnamespace LinearExtract\n")


def linked(source, here, *, exact=False, family=None, ordering=None):
    values = operands(here)
    outcome = source_path(here, "OutcomeCalls.lean").read_text()
    budget = source_path(here, "OperationBudgetProbe.lean").read_text()
    binary = source_path(here, "BinaryCalls.lean").read_text()
    numbers = source_path(here, "NumberDomainProbe.lean").read_text()

    if "sorry" in source or "admit" in source or "native_decide" in source:
        raise ValueError("Incomplete linear evaluator extraction")
    original = source
    names = {}

    def share(key, reference, ns, expected=None):
        nonlocal source
        actual = declaration(original, key)
        if expected is None:
            expected = declaration(reference, key)
        checked = qualify_collection_arc(actual) if key == "value.Collection" else actual
        if compact(checked) != compact(expected):
            raise ValueError(f"Different linear declaration {key}: {compact(checked)} != {compact(expected)}")
        names[key] = ns + "." + key
        constructors = re.findall(r"(?m)^\| (\w+) :", expected)
        for ctor in constructors:
            names[key + "." + ctor] = names[key] + "." + ctor
        source = once(source, definition(original, key) + "\n\n", "")

    for key in ("value.Value", "value.Entry", "value.Collection", "value.CollectionBacking",
                "value.FunctionValue", "syntax.ast.Op", "syntax.ast.Op.text"):
        share(key, values, "OperandCall")
    arc = "alloc.rcs.arc.Arc"
    share(arc, values, "OperandCall", f"axiom {arc} (T : Type _) : Type")
    layout = "value.ValueLayout"
    if not declaration(values, layout).startswith("structure "):
        raise ValueError("Expected the shared concrete value layout")
    share(layout, values, "OperandCall", f"axiom {layout} : Type")
    share("value.Kinds", values, "OperandCall")

    for key in ("diagnostic.Span", "diagnostic.Diagnostic", "number.Number",
                "number.Repr", "number.WideNumber", "number.NarrowNumber", "number.NarrowFlags",
                "number.render_segments.DigitDomain", "feelite_decnum.DecimalScale",
                "feelite_decnum.Uint256", "feelite_decnum.fixed_exact.normalized.FixedExactDecimal",
                "eval.failure.EvaluationFailure"):
        share(key, numbers, "feelite")
    slots = "number.WideSlots"
    if budget.splitlines().count(f"abbrev {slots} := feelite.{slots}") != 1:
        raise ValueError("Different budget number storage alias")
    share(slots, numbers, "feelite", f"axiom {slots} : Type")
    source = number_clone(source, numbers)
    if family == "LinearIndex":
        share("feelite_decnum.fixed_index.FixedI64", numbers, "feelite")
    key = "environment.DivisionMode"
    if not declaration(numbers, key).startswith("inductive "):
        raise ValueError(f"Expected shared {key} type")
    share(key, numbers, "feelite", f"axiom {key} : Type")
    failure = "outcome.RuntimeFailure"
    failures = source_path(here, "FailureConversions.lean").read_text()
    share(failure, failures, "feelite")
    share("outcome.HostErrorPayload", failures, "feelite")

    for key in ("std.collections.hash.map.HashMap", "core.hash.BuildHasherDefault", "slot_map.SlotHasher",
                "evaluation_context.EvaluationContext", "host_callbacks.ValidHostFunction",
                "eval.state.Evaluation"):
        share(key, budget, "PowerBudgetExtract")

    for key in ("ContextEntry", "IterationBinding", "Arguments", "RowName", "NameFallback", "ExprKind",
                "Expr", "Bracket", "ParsedTree", "ScalarConversion", "Conversion", "NamedArguments",
                "FilterMode", "CalleeKind", "IterationKind"):
        share("syntax.ast." + key, outcome, "OutcomeCall")
    source_type = "syntax.ast.SourceType"
    if exact or ordering is not None:
        if not declaration(original, source_type).startswith("inductive " + source_type + " where"):
            raise ValueError("Missing concrete source type in exact evaluator")
    else:
        share(source_type, outcome, "OutcomeCall")
    for key in re.findall(r"(?m)^inductive (syntax\.names\.\w+) where$", outcome):
        share(key, outcome, "OutcomeCall")
    share("logic_truth.LogicalOp", outcome, "OutcomeCall")

    empty_mutual = "mutual\n\nend\n\n"
    if source.count(empty_mutual) != 2:
        raise ValueError("Unexpected linked mutual declarations")
    source = source.replace(empty_mutual, "")

    def qualify(code):
        pattern = re.compile(r"(?<![.\w])(" + "|".join(re.escape(key) for key in
                             sorted(names, key=len, reverse=True)) + r")(?![.\w])")
        return pattern.sub(lambda match: names[match[0]], code)

    def callee(key, reference, target, expected=None):
        nonlocal source
        stub = declaration(original, key)
        prefix = "axiom " + key
        if not compact(stub).startswith(prefix + " : "):
            raise ValueError(f"Expected opaque linear dependency {key}")
        signature = qualify(compact(stub)[len(prefix) + 3:])
        if expected is None:
            expected = arrow_type(key, declaration(reference, key))
        if compact(signature) != compact(expected):
            raise ValueError(f"Different linear callee signature for {key}: {signature} != {expected}")
        source = once(source, definition(source, key), f"abbrev {key} :\n  {signature} :=\n  {target}.{key}")

    if budget.splitlines().count("abbrev diagnostic.Span := feelite.diagnostic.Span") != 1:
        raise ValueError("Unexpected budget span alias")
    callee("eval.operate_binary", binary, "BinaryExtract",
           once(arrow_type("eval.operate_binary", declaration(binary, "eval.operate_binary")),
                "PowerBudgetExtract.diagnostic.Span", "feelite.diagnostic.Span"))
    negate = "eval.finish_negate"
    if family == "LinearScalar":
        callee(negate, source_path(here, "LinearArithmetic.lean").read_text(), "StackExtract")
    elif family == "LinearArithmetic":
        key = "number.Number.negated"
        signature = arrow_type(key, declaration(numbers, key))
        share(key, numbers, "feelite", f"axiom {key} : {signature}")
        body = declaration(source, negate)
        if not body.startswith("def " + negate):
            raise ValueError("Missing extracted negation body")
        negate_body = re.sub(r"(?<![.\w])eval\.failure\.type_error\b",
                             "OperandCall.eval.failure.type_error", qualify(body))
        signature = compact(arrow_type(negate, negate_body))
        source = once(source, definition(source, negate),
                      f"abbrev {negate} :\n  {signature} :=\n  StackExtract.{negate}")
    if family in ("LinearString", "LinearStringNamed"):
        key = "eval.finish_conversion"
        renderer = source_path(here, "RenderCalls.lean").read_text()
        signature = arrow_type(key, declaration(renderer, key))
        signature = signature.replace("eval.state.Evaluation", "PowerBudgetExtract.eval.state.Evaluation")
        signature = signature.replace("syntax.ast.Conversion", "OutcomeCall.syntax.ast.Conversion")
        callee(key, renderer, "RenderExtract", qualify(signature))
    callee("eval.data_units", binary, "BinaryExtract")
    cancel = "evaluation_context.EvaluationContext.is_cancelled"
    shared_cancel = "PowerBudgetExtract.evaluation_context.EvaluationContext → Result Bool"
    callee(cancel, budget, "PowerBudgetExtract", shared_cancel)
    string = "alloc.string.String.Insts.CoreConvertFromShared0Str.from"
    share(string, numbers, "feelite")
    account = "eval.account_data"
    signature = arrow_type(account, declaration(budget, account))
    signature = qualify(signature)
    callee(account, budget, "PowerBudgetExtract", signature)
    if family in ("LinearInterval", "LinearIndex"):
        key = "number.Number.from_i64"
        callee(key, numbers, "feelite", qualify(arrow_type(key, declaration(numbers, key))))
    if family == "LinearInterval":
        memory = "eval.state.Evaluation.spend_memory"
        callee(memory, binary, "BinaryExtract",
               "PowerBudgetExtract.eval.state.Evaluation → feelite.diagnostic.Span → Str → Std.Usize → "
               "Result ((core.result.Result Unit feelite.eval.failure.EvaluationFailure) × "
               "PowerBudgetExtract.eval.state.Evaluation)")
        multiply = "core.num.Usize.saturating_mul"
        callee(multiply, binary, "feelite", "Std.Usize → Std.Usize → Result Std.Usize")
        endpoint = "eval.iteration_endpoint"
        stub = declaration(original, endpoint)
        if compact(stub) != "axiom " + endpoint + " : " + compact(arrow_type(endpoint, declaration(numbers, endpoint))):
            raise ValueError("Different interval endpoint signature")
        subset = "eval.failure.subset_stop"
        subset_body = definition(source, subset)
        if not declaration(original, subset).startswith("def " + subset) or (
                compact(declaration(original, subset)) != compact(declaration(numbers, subset))):
            raise ValueError("Different interval diagnostic leaf")
        source = once(source, subset_body + "\n\n", "")
        endpoint_blocks = tuple(key for key in declarations(numbers)
                                if key == endpoint or key.startswith(endpoint + "."))
        linked_endpoint = "\n\n".join(definition(numbers, key) for key in endpoint_blocks)
        for key in ("number.Number.exact_operand_ref", "feelite_decnum.fixed_index.bounded_integer_endpoint",
                    "feelite_decnum.fixed_index.IntegerEndpointError"):
            linked_endpoint = re.sub(r"(?<![.\w])" + re.escape(key) + r"\b", "feelite." + key, linked_endpoint)
        source = once(source, definition(original, endpoint), subset_body + "\n\n" + linked_endpoint)
    if family == "LinearIndex":
        operand = "feelite_decnum.fixed_exact.normalized.ExactDecimalRef"
        if not declaration(numbers, operand).startswith(f"structure {operand} where\n"):
            raise ValueError("Missing the extracted exact operand type")
        share(operand, numbers, "feelite", f"axiom {operand} : Type")
        for key in ("number.Number.exact_operand_ref", "feelite_decnum.fixed_index.fixed_i64"):
            callee(key, numbers, "feelite", qualify(arrow_type(key, declaration(numbers, key))))
    for key in ("diagnostic.Diagnostic.at_operation", "eval.failure.semantic_stop"):
        callee(key, numbers, "feelite", qualify(arrow_type(key, declaration(numbers, key))))
    callee("eval.failure.type_error", values, "OperandCall",
           qualify(arrow_type("eval.failure.type_error", declaration(values, "eval.failure.type_error"))))
    for kind in ("RuntimeFailure", "Diagnostic"):
        key = f"eval.failure.EvaluationFailure.Insts.CoreConvertFrom{kind}.from"
        callee(key, failures, "feelite", qualify(arrow_type(key, declaration(failures, key))))

    key = "diagnostic.Diagnostic.new"
    stub = declaration(original, key)
    parameters = "{T0 : Type _} (coreconvertIntoT0StringInst : core.convert.Into T0 String)"
    if compact(stub) != f"axiom {key} {parameters} : diagnostic.Span → Str → T0 → Result diagnostic.Diagnostic":
        raise ValueError("Different linear diagnostic constructor")
    if not compact(declaration(numbers, key)).startswith(
            f"def {key} {parameters} (span : diagnostic.Span) (code : Str) (message : T0) : "
            "Result diagnostic.Diagnostic :="):
        raise ValueError("Different shared diagnostic constructor")
    source = once(source, definition(source, key), stub.replace("axiom ", "abbrev ", 1) +
                  "\n  := @feelite.diagnostic.Diagnostic.new T0 coreconvertIntoT0StringInst")

    for key in ("eval.source_eval.evaluate", "eval.source_eval.step", "eval.eval_builtin_values",
                "eval.state.StepBudget.spend_step", "eval.source_eval.step_refusal",
                "eval.linear.LinearProgram.lower"):
        if not declaration(original, key).startswith("def " + key):
            raise ValueError("Missing actual linear body: " + key)
    bodies = []
    if family in ("LinearInterval", "LinearIndex"):
        bodies.append("eval.source_eval.step_outlined")
    if family == "LinearIndex":
        bodies.extend(("eval.source_eval.filter_receiver", "eval.source_eval.finish_filter_index"))
    for key in bodies:
        if not declaration(original, key).startswith("def " + key):
            raise ValueError("Missing actual linear body: " + key)
    for field in ("name", "value"):
        source = once(source, f"(value.Entry.mk «name» value).{field}",
                      f"LinearExtract.value.Entry.{field} (value.Entry.mk «name» value)")
    if not exact and ordering is None:
        source = once(source, "let v ← value.Value.source_function",
                      "let v ← LinearExtract.value.Value.source_function")
    source = once(source, "module\npublic import Aeneas\n@[expose] public section",
                  "import OutcomeCalls\nimport DirectCalls")
    source = once(source, "namespace LinearExtract\n",
                  "namespace LinearExtract\n\n"
                  "local instance : HOr OperandCall.value.Kinds OperandCall.value.Kinds OperandCall.value.Kinds :=\n"
                  "  inferInstanceAs (HOr Std.U8 Std.U8 Std.U8)\n")
    source = answer_definitions(empty_vector_definitions(take_definition(qualify(source))))
    if family == "LinearArithmetic":
        source = once(source, "namespace LinearExtract\n",
                      "namespace StackExtract\n\n" + copied(original, negate, negate_body) +
                      "\n\nend StackExtract\n\nnamespace LinearExtract\n")
    if ordering is not None:
        source = exact_dependencies(source)
        source = ordering_dependencies(source, ordering, here)
        source = re.sub(r"\bLinearExtract\b", "LinearOrderingExtract", source)
    elif family == "LinearIndex":
        source = exact_dependencies(source)
        source = index_dependencies(source, here)
        source = re.sub(r"\bLinearExtract\b", "LinearIndexExtract", source)
    elif exact:
        source = exact_dependencies(source)
        source = call_dependencies(source, here, family)
        if family == "LinearStringNamed":
            source = named_placement_dependencies(source)
        if family == "LinearInterval":
            source = interval_dependencies(source, here)
        source = re.sub(r"\bLinearExtract\b", (family or "LinearExact") + "Extract", source)
    return source


if __name__ == "__main__":
    if sys.argv[1] == "--outcome":
        source, output = map(Path, sys.argv[2:])
        arc = "alloc.rcs.arc.Arc"
        output.write_text(once(source.read_text(), f"abbrev {arc} := PrepareInputExtract.{arc}",
                               f"abbrev {arc} := OperandCall.{arc}"))
    elif sys.argv[1] == "--ordering":
        source, host, output = map(Path, sys.argv[2:])
        output.write_text(linked(source.read_text(), regenerated_models(__file__),
                                 ordering=host.read_text()))
    elif sys.argv[1] == "--family":
        family, source, output = sys.argv[2:]
        if family not in ("LinearArithmetic", "LinearDecimal", "LinearScalar", "LinearString",
                          "LinearStringNamed", "LinearCount", "LinearAggregate",
                          "LinearInterval", "LinearIndex"):
            raise ValueError("Unknown linear family " + family)
        Path(output).write_text(linked(Path(source).read_text(), regenerated_models(__file__),
                                       exact=True, family=family))
    else:
        exact = sys.argv[1] == "--exact"
        source, output = map(Path, sys.argv[2:] if exact else sys.argv[1:])
        output.write_text(linked(source.read_text(), regenerated_models(__file__), exact=exact))
