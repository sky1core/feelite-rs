# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
from importlib import import_module
import re
import sys

from aeneas_declarations import arrow_type, copied


def get(text, name):
    head, = re.finditer(r"(?m)^(?:def|impl_def|inductive|axiom|structure)\s+" + re.escape(name) + r"(?=\s|$)", text)
    return text[head.start():].split("\n\n", 1)[0].rstrip()


def shared(left, right, *names):
    for name in names:
        if get(left, name) != get(right, name):
            raise ValueError("Different literal declaration: " + name)


def matches(stubs, bodies, name):
    stub = " ".join(get(stubs, name).split())
    if stub != "axiom " + name + " : " + arrow_type(name, get(bodies, name)):
        raise ValueError("Different type for " + name)


def header(dependency, namespace):
    return f"""import {dependency}

open Aeneas Aeneas.Std Result ControlFlow Error

noncomputable section
namespace {namespace}"""


def digits(raw, domain):
    record = "number.literal.DecimalDigits"
    shared(raw, domain, record)
    zero = "number.literal.INITIAL_FRACTIONAL"
    if get(raw, zero) != f"def {zero} : Std.Usize := 0#usize" or raw.count(zero) != 2:
        raise ValueError("Unexpected fractional initializer")
    names = ("core.option.Option.Insts.CoreCmpPartialEqOption.eq", "core.str.iter.Bytes",
             "core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.next",
             "core.str.Str.len", "core.str.Str.bytes", "number.literal.LiteralFailure",
             "number.literal.MAX_DECIMAL_INPUT_BYTES", "number.literal.check_input_width",
             "number.literal.TextStyle", record, "number.literal.DECIMAL_DIGITS",
             "number.literal.digits_loop.body", "number.literal.digits_loop", "number.literal.digits")
    out = [header("NumberDomainProbe", "LiteralExtract")]
    for name in names:
        part = get(raw, name)
        if name == record:
            out.append(f"abbrev {record} := feelite.{record}")
            continue
        if name.startswith("number.") and part.startswith("axiom "):
            raise ValueError("Missing literal definition: " + name)
        if name == "number.literal.digits":
            args = f"number.literal.digits_loop iter digits false true false 0#usize {zero} 0#usize false"
            if args not in " ".join(part.split()):
                raise ValueError("Unexpected literal loop arguments")
            out.append(part.replace(zero, "0#usize"))
        else:
            out.append(copied(raw, name, part))
    return out + ["end LiteralExtract\nend\n"]


def width(raw):
    main = "syntax.token.numeric_width"
    closure = main + ".closure"
    predicate = closure + ".closure"
    call = closure + ".Insts.CoreOpsFunctionFnTupleShared1SliceU8Usize.call"
    mutable = predicate + ".Insts.CoreOpsFunctionFnMutTupleShared3Shared2U8Bool"
    once = predicate + ".Insts.CoreOpsFunctionFnOnceTupleShared3Shared2U8Bool"
    adapter = "core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator"
    count = "core.iter.traits.iterator.Iterator.count.default"
    out = [header("Aeneas", "WidthExtract")]
    for name in (count, adapter, "core.num.U8.is_ascii_digit", closure, predicate,
                 mutable + ".call_mut", once + ".call_once", once, mutable, call, main):
        part = get(raw, name)
        if name == adapter:
            if not part.startswith("impl_def\n"):
                raise ValueError("Unexpected TakeWhile implementation")
            part = part.replace("impl_def\n", "def\n", 1)
        elif name != count and not part.startswith(("def ", "def\n")):
            raise ValueError("Missing number width definition: " + name)
        if name in (call, mutable + ".call_mut", once + ".call_once"):
            part = part.replace("(c : " + closure, "(_c : " + closure, 1)
        out.append(copied(raw, name, part.replace(predicate, main + ".predicate")))
    return out + ["end WidthExtract\nend\n"]


def parser_body(raw, cursor, domain):
    parser = "syntax.parser.Parser"
    shared(cursor, raw, "diagnostic.Span", "syntax.token.TokenKind", "syntax.token.Token", "syntax.ast.Op")
    shared(cursor, domain, "alloc.rcs.arc.Arc")
    if get(raw, parser) != "axiom " + parser + " : Type":
        raise ValueError("Expected the opaque parser in the atom probe")
    matches(raw, cursor, parser + ".bump")
    bracket = "syntax.ast.Bracket"
    if get(cursor, bracket) != "axiom " + bracket + " : Type":
        raise ValueError("Expected the opaque bracket in the cursor probe")
    types = ("host_callbacks.ValidHostFunction", "host_shapes.Shape", "syntax.parser.LocalScope",
             "syntax.parser.ExpressionStop", "syntax.parser.ParseExtent", "syntax.parser.OpenBracket")
    out = [copied(cursor, name, get(cursor, name).replace("diagnostic.", "feelite.diagnostic."))
           for name in types]
    for name in ("syntax.token.TokenKind", "syntax.token.Token", "syntax.token.CompileTokens",
                 parser, "syntax.token.CompileTokens.read", parser + ".peek", parser + ".current",
                 parser + ".after_current", parser + ".bump"):
        part = get(cursor, name)
        if part.startswith("axiom ") and name != "syntax.token.CompileTokens.read":
            raise ValueError("Missing cursor definition: " + name)
        part = part.replace("syntax.ast.", "OutcomeCall.syntax.ast.")
        part = part.replace("diagnostic.Span", "feelite.diagnostic.Span")
        out.append(copied(cursor, name, part.replace("alloc.rcs.arc.Arc", "OutcomeCall.alloc.rcs.arc.Arc")))
    return out


def atom(raw, literal, domain, outcome, cursor):
    shared(raw, literal, "number.literal.DecimalDigits", "number.literal.TextStyle",
           "number.literal.LiteralFailure")
    shared(raw, domain, "diagnostic.Span", "diagnostic.Diagnostic", "number.NUMERIC_RANGE_MESSAGE",
           "alloc.string.String.Insts.CoreConvertFromShared0Str")
    shared(raw, outcome, "syntax.ast.Expr", "syntax.ast.ExprKind", "diagnostic.Span",
           "syntax.ast.Expr.span", "syntax.ast.Expr.kind")
    matches(raw, literal, "number.literal.digits")
    for name in ("number.literal.DecimalDigits.into_number", "diagnostic.Diagnostic.with_cause"):
        matches(raw, domain, name)
    generic = " {T0 : Type _} (coreconvertIntoT0StringInst : core.convert.Into T0 String)"
    new = "diagnostic.Diagnostic.new"
    if (" ".join(get(raw, new).split()) != f"axiom {new}{generic} : diagnostic.Span → Str → T0 → Result diagnostic.Diagnostic"
            or " ".join(get(domain, new).split(":=")[0].split()) != f"def {new}{generic} "
            "(span : diagnostic.Span) (code : Str) (message : T0) : Result diagnostic.Diagnostic"):
        raise ValueError("Diagnostic constructor type")
    parser = "syntax.parser.Parser"
    closure = parser + ".atom.closure"
    call = closure + ".Insts.CoreOpsFunctionFnOnceTupleLiteralFailureDiagnostic"
    diagnostic = "number.literal.LiteralFailure.diagnostic"
    out = [header("LiteralDecision", "AtomExtract")]
    out.extend(parser_body(raw, cursor, domain))
    names = ("number.literal.DECIMAL_CAUSE", diagnostic, parser + ".leaf",
             closure, call + ".call_once", call, parser + ".atom")
    for name in names:
        part = get(raw, name)
        if part.startswith("axiom "):
            raise ValueError("Missing parser definition: " + name)
        for prefix, target in (("syntax.ast.", "OutcomeCall."), ("diagnostic.", "feelite."),
                               ("alloc.string.", "feelite."), ("number.NUMERIC_RANGE_MESSAGE", "feelite."),
                               ("number.literal.DecimalDigits", "feelite."),
                               ("number.literal.digits", "LiteralExtract."),
                               ("number.literal.TextStyle", "LiteralExtract."),
                               ("number.literal.LiteralFailure", "LiteralExtract.")):
            part = part.replace(prefix, target + prefix)
        part = part.replace("LiteralExtract." + diagnostic, "diagnosticOf")
        out.append(copied(raw, name, part))
    return out + ["end AtomExtract\nend\n"]


def exponent(exp, raw, numbers, literal):
    byte_iter = "core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8"
    byte_type = "core.str.iter.Bytes"
    count = "core.iter.traits.iterator.Iterator.count.default"
    take = "core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator"
    mutable = "Tuple.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool"
    callback = "WidthExtract.syntax.token.numeric_width.predicate.Insts.CoreOpsFunctionFnMutTupleShared3Shared2U8Bool"
    shared(exp, numbers, count, take)
    shared(exp, literal, byte_type, byte_iter + ".next", "core.str.Str.len", "core.str.Str.bytes")
    signature = " ".join(get(exp, mutable + ".call_mut").split())
    expect = "axiom " + mutable + ".call_mut : Unit → Std.U8 → Result (Bool × Unit)"
    if signature != expect or "call_mut := " + mutable + ".call_mut" not in get(exp, mutable):
        raise ValueError("Unexpected exponent digit callback")
    instance = get(exp, byte_iter)
    if not instance.startswith("impl_def ") or "next := " + byte_iter + ".next" not in instance:
        raise ValueError("Unexpected bytes iterator")
    instance = instance.replace("impl_def " + byte_iter, "def byteIterator")
    instance = instance.replace(byte_type, "LiteralExtract." + byte_type)
    body = get(exp, "syntax.token.exponent_width")
    for src, dst in ((mutable, callback), (byte_iter, "byteIterator"),
                     (count, "WidthExtract." + count), (take, "WidthExtract." + take),
                     ("core.str.Str.len", "LiteralExtract.core.str.Str.len"),
                     ("core.str.Str.bytes", "LiteralExtract.core.str.Str.bytes")):
        if src not in body:
            raise ValueError("Missing exponent call: " + src)
        body = body.replace(src, dst)
    return [copied(exp, byte_iter, instance), copied(exp, "syntax.token.exponent_width", body)]


def trivia(src, raw):
    shared(src, raw, "syntax.token.Lexer", "core.str.Str.as_bytes",
           "Str.Insts.CoreOpsIndexIndex.index",
           "core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr")
    skip = "syntax.token.Lexer.skip_trivia"
    part = get(src, skip)
    lifted = " (bom : Char)"
    call = "core.str.Str.starts_with rest bom"
    if part.count(lifted) != 1 or part.count(call) != 2 or part.count("bom") != 3:
        raise ValueError("Unexpected initial code point")
    part = part.replace(lifted, "").replace(call, "core.str.Str.starts_with rest (Char.ofNat 65279)")
    matches(raw, part, skip)
    return [copied(src, name, get(src, name)) for name in ("core.slice.Slice.first", "core.str.Str.starts_with")] + [
        part.replace("diagnostic.", "feelite.diagnostic.")]


def scanning(src, raw, cursor):
    shared(src, raw, "syntax.token.Lexer", "syntax.token.Token", "syntax.token.TokenKind",
           "diagnostic.Span")
    shared(src, cursor, "syntax.token.CompileTokens", "syntax.token.Token", "syntax.token.TokenKind")
    matches(src, raw, "syntax.token.Lexer.next")
    root = "syntax.token.CompileTokens.scan"
    step = get(src, root + "_next")
    start = get(src, root)
    if not step.startswith("def ") or not step.endswith("partial_fixpoint") or not start.startswith("def "):
        raise ValueError("Expected recursive scan and initializer")

    def linked(part):
        part = part.replace("syntax.token.CompileTokens.scan", "scan")
        part = part.replace("syntax.token.Token", "AtomExtract.syntax.token.Token")
        part = part.replace("syntax.token.CompileTokens", "AtomExtract.syntax.token.CompileTokens")
        return part.replace("diagnostic.", "feelite.diagnostic.")
    return copied(src, root + "_next", linked(step)) + "\n\n" + copied(src, root, linked(start))


def operator_parts(raw, skip, reference):
    shared(raw, reference, "syntax.ast.Op")
    shared(raw, skip, "core.str.Str.starts_with")
    it = "core.array.iter.IntoIter"
    impl = it + ".Insts.CoreIterTraitsIteratorIterator"
    closure = "syntax.token.Lexer.next.closure_1"
    pred = closure + ".Insts.CoreOpsFunctionFnMutTupleShared4PairShared2StrOpBool"
    once = pred.replace("FnMut", "FnOnce")
    out = []
    for name in (it, "Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter",
                 "core.iter.traits.iterator.Iterator.find.default", impl + ".next", impl,
                 closure, pred + ".call_mut", once + ".call_once", once, pred):
        part = get(raw, name)
        if name == impl:
            if not part.startswith("impl_def "):
                raise ValueError("Operator array iterator")
            part = part.replace("impl_def ", "def ", 1)
        if name.startswith(closure) and not part.startswith(("def ", "def\n")):
            raise ValueError("Missing operator predicate: " + name)
        out.append(copied(raw, name, part.replace("syntax.ast.", "OutcomeCall.syntax.ast.")))
    return out


def lexer(raw, numbers, atom, exp, names, literal, skip, tokens, cursor, reference):
    shared(raw, numbers, "core.num.U8.is_ascii_digit")
    shared(raw, atom, "diagnostic.Span", "diagnostic.Diagnostic", "syntax.token.TokenKind",
           "syntax.token.Token", "alloc.string.String.Insts.CoreConvertFromShared0Str")
    shared(raw, names, "syntax.names.ascii_name_char", "syntax.names.name_prefix_len_loop.body",
           "syntax.names.name_prefix_len_loop", "syntax.names.name_prefix_len")
    matches(raw, numbers, "syntax.token.numeric_width")
    matches(raw, exp, "syntax.token.exponent_width")
    shared(raw, atom, "number.literal.LiteralFailure", "diagnostic.Diagnostic.new")
    for definition in ("syntax.token.syntax", "syntax.token.Lexer.next", "syntax.token.Lexer.span"):
        if not get(raw, definition).startswith("def "):
            raise ValueError("Expected lexer definition: " + definition)
    matches(raw, atom, "number.literal.LiteralFailure.diagnostic")
    matches(raw, literal, "number.literal.check_input_width")
    idx = "core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr"
    for method in ("core.char.methods.Char.len_utf8", "core.num.U8.is_ascii",
                   "core.num.U8.is_ascii_alphabetic", "core.num.U8.is_ascii_digit", "core.str.Str.as_bytes",
                   "Str.Insts.CoreOpsIndexIndex.index", idx, *(idx + "." + m for m in
                   ("get", "get_mut", "get_unchecked", "get_unchecked_mut", "index", "index_mut"))):
        if method.startswith("core.num.U8."):
            matches(names, raw, method)
        else:
            shared(raw, names, method)
    for method in ("syntax.names.non_ascii_name_char", "syntax.names.nfc"):
        matches(raw, names, method)
    out = [header("WidthCalls\nimport PlainCalls\nimport IdentifierCall", "LexerExtract")]
    for name in ("core.option.Option.Insts.CoreOpsTry_traitTry.branch",
                 "core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual",
                 "core.str.Str.strip_prefix"):
        out.append(copied(exp, name, get(exp, name)))
    for name in ("core.char.methods.Char.len_utf8", "core.char.methods.Char.is_ascii",
                 "core.num.U8.is_ascii", "core.num.U8.is_ascii_alphabetic",
                 "core.str.iter.Chars.Insts.CoreIterTraitsIteratorIteratorChar.count",
                 "core.str.Str.as_bytes", "Str.Insts.CoreOpsIndexIndex.index"):
        out.append(copied(raw, name, get(raw, name)))
    for side in ("To", "From"):
        instance = "core.ops.range.Range" + side + "Usize.Insts.CoreSliceIndexSliceIndexStrStr"
        for name in [instance + "." + method for method in
                     ("index_mut", "index", "get_unchecked_mut", "get_unchecked", "get_mut", "get")] + [instance]:
            out.append(copied(raw, name, get(raw, name)))
    for name in ("syntax.names.ascii_name_char", "syntax.names.non_ascii_name_char",
                 "syntax.names.name_prefix_len_loop.body", "syntax.names.name_prefix_len_loop",
                 "syntax.names.name_prefix_len", "syntax.token.Lexer", "syntax.token.syntax",
                 "syntax.token.Lexer.span", "syntax.token.Lexer.skip_trivia", "syntax.token.Lexer.next"):
        if name == "syntax.names.non_ascii_name_char":
            out.extend(copied(names, key, get(names, key)) for key in (
                "U32.Insts.CoreConvertFromChar.from", "core.str.Str.len", "core.str.Str.is_empty",
                "core.str.Str.is_ascii", "unicode_ident.is_xid_start", "unicode_ident.is_xid_continue",
                "unicode_normalization.quick_check.is_nfc", "syntax.names.excluded_non_ascii",
                "syntax.names.non_ascii_name_char", "syntax.names.nfc"))
            continue
        if name == "syntax.token.Lexer":
            out.append(copied(names, "syntax.names.identifier", get(names, "syntax.names.identifier")))
            out.extend(exponent(exp, raw, numbers, literal))
        if name == "syntax.token.Lexer.skip_trivia":
            out.extend(trivia(skip, raw))
            out.extend(operator_parts(raw, skip, reference))
            continue
        part = get(raw, name)
        part = part.replace("number.literal.LiteralFailure.diagnostic", "AtomExtract.diagnosticOf")
        for source, target in (("number.literal.check_input_width", "LiteralExtract."),
                               ("diagnostic.", "feelite."), ("alloc.string.", "feelite."),
                               ("syntax.token.Token", "AtomExtract."),
                               ("syntax.ast.", "OutcomeCall."),
                               ("core.num.U8.is_ascii_digit", "WidthExtract."),
                               ("syntax.token.numeric_width", "WidthExtract.")):
            part = part.replace(source, target + source)
        part = part.replace("OutcomeCall.syntax.ast.Op.", "OperandCall.syntax.ast.Op.")
        if name == "syntax.token.Lexer.next":
            if part.count("syntax.token.unsupported") != 1:
                raise ValueError("Missing token rejection")
            part = part.replace("syntax.token.unsupported", "AtomExtract.syntax.token.unsupported")
        out.append(copied(raw, name, part.replace("syntax.token.syntax", "syntax.token.syntax_error")))
    out.append(scanning(tokens, raw, cursor))
    return out + ["end LexerExtract\nend\n"]


def plain_body(probe, binary):
    raw = probe("PlainProbe")
    shared(raw, probe("CursorProbe"), "syntax.parser.Parser",
           "syntax.parser.LocalScope", "syntax.parser.ExpressionStop", "syntax.parser.OpenBracket",
           "host_callbacks.ValidHostFunction", "host_shapes.Shape")
    shared(raw, probe("PrepareInputProbe"), "core.alloc.AllocatorClone",
           "alloc.alloc.Global.Insts.CoreAllocAllocatorClone", "Str.Insts.CoreCmpOrd.cmp", "alloc.rcs.arc.Arc",
           "alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone", "alloc.rcs.arc.Arc.Insts.CoreConvertAsRef.as_ref")
    shared(raw, probe("OutcomeProbe"), "syntax.ast.ExprKind", "syntax.ast.Expr", "syntax.ast.CalleeKind",
           "syntax.ast.Bracket", "syntax.ast.FilterMode", "syntax.ast.RowName", "syntax.ast.NameFallback",
           "alloc.rcs.arc.Arc")
    shared(raw, probe("AtomProbe"), "syntax.parser.Parser.leaf", "diagnostic.Span")
    shared(raw, probe("FindProbe"), "syntax.parser.find_ordered_name",
           "syntax.parser.find_ordered_name_loop", "syntax.parser.find_ordered_name_loop.body")
    if get(raw, "diagnostic.Diagnostic") != "axiom diagnostic.Diagnostic : Type":
        raise ValueError("Unexpected plain-reference diagnostic")
    parser = "syntax.parser.Parser."
    main = parser + "resolve_plain_reference"
    eq = "Str.Insts.CoreCmpPartialEqStr.eq"
    shared(raw, probe("ValidNameProbe"), eq)
    from_str = "alloc.rcs.arc.ArcStr.Insts.CoreConvertFromShared0Str.from"
    shared(raw, binary.replace("OperandCall.alloc.rcs.arc.Arc", "alloc.rcs.arc.Arc"), from_str)
    last = "core.slice.Slice.last"
    shared(raw, probe("ReadProbe"), last)
    insert = "core.option.Option.get_or_insert"
    if " ".join(get(raw, insert).split()) != (
            f"axiom {insert} {{T : Type _}} : Option T → T → Result (T × (T → Option T))"):
        raise ValueError("Unexpected get_or_insert signature")
    if raw.count('core.option.Option.expect o (toStr "open bracket")') != 1:
        raise ValueError("Unexpected mutable bracket option")
    last_mut = "core.slice.Slice.last_mut"
    last_mut_model = get(import_module("link-linear-model").last_mut_definition(raw), last_mut)
    out = [header("InputLookup\nimport AtomCalls\nimport FindProbe\nimport DirectCalls", "AtomExtract"),
           copied(raw, eq, get(raw, eq)),
           "def lastBracket {T : Type _} (s : Slice T) : Result (Option T) := ok s.val.getLast?",
           last_mut_model,
           """def bracketOrInsert {T : Type _} (current : Option T) (value : T) :
  Result (T × (T → Option T)) :=
  match current with
  | some present => ok (present, some)
  | none => ok (value, some)""",
           """def expectBracket {T : Type _} (value : Option T) (message : Str) :
  Result (T × (T → Option T)) := do
  let present ← Aeneas.Std.core.option.Option.expect value message
  ok (present, some)"""]
    callee = get(raw, "syntax.ast.Callee")
    out.append(copied(raw, "syntax.ast.Callee", callee.replace("diagnostic.Span", "feelite.diagnostic.Span")
                      .replace("syntax.ast.CalleeKind", "OutcomeCall.syntax.ast.CalleeKind")))
    for name in re.findall(r"(?m)^(?:def|impl_def|inductive|axiom|structure)\s+(\S+)", raw):
        if not (name.startswith(main) or name in (
                "syntax.names.BareReferenceRestriction", "syntax.names.BareReferenceRestriction.diagnostic",
                "syntax.parser.ReferenceAction", "syntax.parser.LocalBinding", "syntax.parser.LocalScope.get",
                parser + "bare_name_call_suffix", parser + "mark_row_brackets", parser + "value_reference",
                parser + "bracket_reference", "syntax.token.unsupported", "diagnostic.Span.join")):
            continue
        part = get(raw, name)
        callback = main + ".closure_1.Insts.CoreOpsFunctionFnTupleUsizeOrdering.call"
        if name.startswith(main) and part.startswith("axiom ") and name != callback:
            raise ValueError("Missing name resolution: " + name)
        for prefix, target in (("syntax.ast.", "OutcomeCall."), ("syntax.names.Builtin", "OutcomeCall."),
                               ("syntax.parser.find_ordered_name", "HostLookup."), ("diagnostic.", "feelite."),
                               ("alloc.string.", "feelite."), ("alloc.rcs.arc.Arc", "PrepareInputExtract."),
                               ("alloc.alloc.Global.Insts.CoreAllocAllocatorClone", "PrepareInputExtract."),
                               ("Str.Insts.CoreCmpOrd.cmp", "PrepareInputExtract.")):
            part = part.replace(prefix, target + prefix)
        part = re.sub(r"OutcomeCall\.syntax\.ast\.Callee\b", "syntax.ast.Callee", part)
        part = re.sub(r"(?<![.\w])core\.slice\.Slice\.last\b(?!\.)", "lastBracket", part)
        part = part.replace(insert, "bracketOrInsert")
        part = part.replace("core.option.Option.expect", "expectBracket")
        part = part.replace("PrepareInputExtract." + from_str, "BinaryExtract." + from_str)
        out.append(copied(raw, name, part.replace("feelite.diagnostic.Span.join", "joinReferenceSpan")))
    return out + ["end AtomExtract\nend\n"]


def reference_body(probe):
    plain = probe("PlainProbe")
    head = probe("HeadProbe")
    ref = probe("ReferenceProbe")
    valid = probe("ValidNameProbe")
    cursor = probe("CursorProbe")
    parser = "syntax.parser.Parser"
    action = "syntax.parser.ReferenceAction"
    shared(head, plain, action, "syntax.token.unsupported", "diagnostic.Span")
    shared(ref, plain, action, "syntax.names.BareReferenceRestriction", parser, "diagnostic.Span")
    shared(head, valid, "Str.Insts.CoreCmpPartialEqStr.eq")
    shared(ref, valid, "syntax.names.ReferenceName", "syntax.names.reference_name")
    shared(head, probe("OutcomeProbe"), "syntax.ast.Op", "syntax.ast.IterationKind")
    for src in (head, ref):
        shared(src, cursor, "syntax.token.TokenKind", "syntax.token.Token", parser)
        matches(src, cursor, parser + ".current")
    matches(ref, plain.replace("(«name» : Str)", "(word : Str)"), parser + ".resolve_plain_reference")
    matches(head, ref.replace("(«name» : Str)", "(word : Str)"), parser + ".prepare_reference")
    matches(head, valid, "syntax.names.keyword")
    matches(head, probe("AtomProbe"), parser + ".atom")
    matches(head, cursor, parser + ".bump")
    matches(valid, probe("TextPredicateProbe"), "syntax.names.identifier")
    out = [header("LexerCalls", "AtomExtract")]

    def emit(src, names):
        for name in names:
            part = get(src, name)
            if name == "syntax.names.identifier":
                part = "abbrev syntax.names.identifier := LexerExtract.syntax.names.identifier"
            for key, ns in (("syntax.ast.", "OutcomeCall."), ("syntax.names.Builtin", "OutcomeCall."),
                            ("diagnostic.", "feelite."), ("alloc.rcs.arc.Arc", "OutcomeCall.")):
                part = part.replace(key, ns + key)
            part = re.sub(r"OutcomeCall\.syntax\.ast\.Callee\b", "syntax.ast.Callee", part)
            part = part.replace("OutcomeCall.syntax.ast.Op.", "OperandCall.syntax.ast.Op.")
            out.append(part if name == "syntax.names.identifier" else copied(src, name, part))

    emit(valid, ("syntax.names.identifier", "syntax.names.keyword",
                 "syntax.names.ReferenceName", "syntax.names.reference_name",
                 "syntax.names.reserved_definition", "syntax.names.valid_declaration_name"))
    emit(ref, ("core.option.Option.and_then", parser + ".owner_stop"))
    method = parser + ".prepare_reference"
    emit(ref, [n for n in re.findall(r"(?m)^def\s+(\S+)", ref)
               if n.startswith(method) and not n.startswith(method + ".closure_1")])
    emit(head, ("syntax.parser.entry.CallHead", "syntax.parser.entry.Head", "syntax.parser.entry.Head.Ready.constructor",
                "Tuple.Insts.CoreOpsFunctionFnOnceTupleExprHead.call_once", "Tuple.Insts.CoreOpsFunctionFnOnceTupleExprHead",
                "syntax.token.excluded_range", "syntax.parser.primary_exclusion", "syntax.parser.entry.Parser.expression_head"))
    return out + ["end AtomExtract\nend\n"]


def parse_body(probe):
    actor = "syntax.parser.Parser"
    prefix = "syntax.parser.entry."
    entry = prefix + "Parser."
    token = ("diagnostic.Span", "syntax.token.Token", "syntax.token.TokenKind")
    cursor = probe("CursorProbe")
    declared = probe("DeclaredProbe")
    action = probe("ActionProbe")
    head = probe("HeadProbe")
    loop = probe("FlowProbe")
    tail = probe("TailProbe")
    for src in (declared, head, action):
        shared(cursor, src, *token)
        matches(src, cursor, actor + ".current")
    shared(declared, cursor, actor, "syntax.token.CompileTokens")
    shared(declared, tail, actor, "syntax.token.CompileTokens")
    shared(loop, head, prefix + "Head")
    if (get(loop, prefix + "CallHead") != "axiom syntax.parser.entry.CallHead : Type" or
            not get(head, prefix + "CallHead").startswith("inductive ")):
        raise ValueError("Unexpected call head")
    shared(action, head, "syntax.ast.Op")
    shared(action, probe("OutcomeProbe"), "syntax.ast.Op")
    shared(loop, tail, prefix + "TailProgress")
    shared(loop, action, "syntax.parser.Infix")
    shared(loop, declared, actor, "syntax.token.CompileTokens")
    shared(loop, probe("OutcomeProbe"), "syntax.ast.Expr", "syntax.ast.ExprKind", "syntax.ast.Op")
    matches(loop, cursor, actor + ".current")
    shared(action, tail, "syntax.parser.TailAction")
    matches(head, probe("AtomProbe"), actor + ".atom")
    matches(tail, cursor, actor + ".bump")
    matches(tail, action, actor + ".tail_action")
    matches(loop, head, entry + "expression_head")
    matches(loop, tail, entry + "tail_until_invocation")
    matches(declared, loop, entry + "expression")
    out = [header("ReferenceCalls", "AtomExtract")]
    infix = actor + ".tail_action.closure"
    parts = [(action, ("syntax.ast.Op.precedence", "syntax.parser.Infix", "syntax.parser.TailAction",
                       infix, infix + ".Insts.CoreOpsFunctionFnPairInfixU8TailAction.call",
                       actor + ".tail_action")),
             (tail, (prefix + "TailProgress", entry + "tail_until_invocation")),
             (loop, ("alloc.vec.Vec.pop", "diagnostic.Span.join", "syntax.token.limit",
                     "syntax.parser.MAX_AST_DEPTH", "syntax.parser.AST_LIMIT_MESSAGE",
                     actor + ".finish_node", actor + ".infix_tail", "syntax.parser.Label",
                     prefix + "ConditionalPhase", prefix + "ContextFrame", prefix + "IterationPhase",
                     prefix + "PendingHead", prefix + "ExpressionFrame", prefix + "Resume",
                     entry + "resume_expression", entry + "arithmetic_head",
                     entry + "arithmetic_tail", entry + "expression")),
             (declared, (actor + ".unexpected_token", "syntax.parser.parse_declared"))]
    for src, names in parts:
        for name in names:
            part = get(src, name)
            if part.startswith("axiom ") and name not in (
                    prefix + "CallHead", prefix + "ConditionalPhase", prefix + "ContextFrame",
                    prefix + "IterationPhase", "syntax.parser.Label", actor + ".unexpected_token", "alloc.vec.Vec.pop"):
                raise ValueError("Missing parser body: " + name)
            part = part.replace("syntax.ast.Op.precedence", "precedenceOf")
            for old, parent in (("syntax.ast.", "OutcomeCall."), ("diagnostic.", "feelite."),
                                ("logic_truth.", "OutcomeCall."), ("alloc.rcs.arc.Arc", "OutcomeCall.")):
                part = part.replace(old, parent + old)
            part = part.replace("OutcomeCall.syntax.ast.Op.", "OperandCall.syntax.ast.Op.")
            if name == actor + ".finish_node":
                if part.count("self") != 1 or "(self : syntax.parser.Parser)" not in part:
                    raise ValueError("Expected unused parser state in finish_node")
                part = part.replace("(self :", "(_self :")
            part = part.replace("feelite.diagnostic.Span.join", "joinSpan")
            part = part.replace("alloc.string.String.", "feelite.alloc.string.String.")
            if name == entry + "arithmetic_head":
                out.append("mutual")
            out.append(copied(src, name, part))
            if name == entry + "arithmetic_tail":
                out.append("end")
    return out + ["end AtomExtract\nend\n"]


def public_body(probe):
    public = probe("CompiledProbe")
    options = probe("OptionsProbe")
    domain = probe("NumberDomainProbe")
    prog = probe("ProgramProbe")
    entry = probe("DeclaredProbe")
    arc = "alloc.rcs.arc.Arc"
    record = "program.SourceRecord"
    own = "Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0StrArcStr"
    diagnostic = "diagnostic.Diagnostic"
    config = "compile_options.CompileOptions"
    check = "compile_options.check_source_options"
    clone = "environment.Environment.Insts.CoreCloneClone"
    from_str = arc + "Str.Insts.CoreConvertFromShared0Str"
    shared(options, domain, "diagnostic.Span", "core.str.converts.from_utf8", "core.str.error.Utf8Error",
           "alloc.string.String.Insts.CoreConvertFromShared0Str")
    shared(public, options, diagnostic + ".at_source", arc, own, own + ".call_once", config)
    shared(public, prog, arc + ".Insts.CoreOpsDerefDeref.deref", record, "program.Program")
    prep = probe("PrepareInputProbe")
    shared(public, prep, "environment.Environment", "host_callbacks.ValidHostFunction",
           "host_shapes.Shape", arc + ".Insts.CoreConvertAsRef.as_ref")
    matches(public, prep, clone + ".clone")
    shared(public, entry, "host_callbacks.ValidHostFunction", "host_shapes.Shape")
    shared(public, probe("LexerProbe"), "core.str.Str.as_bytes")
    shared(options, probe("AtomProbe"), diagnostic + ".new")
    lower = "eval.linear.LinearProgram.lower"
    if " ".join(get(public, lower).split()) != (
            f"axiom {lower} : syntax.ast.ParsedTree → Result eval.linear.LinearProgram"):
        raise ValueError("Unexpected compiler lowering signature")
    def signature(name, bodies):
        def normalized(src):
            part = " ".join(get(src, name).split())
            if "ArcStr" in part or "(alloc.rcs.arc.Arc Str)" not in part:
                raise ValueError("Unexpected Arc argument: " + name)
            return part.replace("(alloc.rcs.arc.Arc Str)", "ArcStr")
        matches(normalized(public), normalized(bodies), name)
    signature(diagnostic + ".at_source", prog)
    signature("syntax.parser.parse_declared", entry)
    matches(public, probe("ScanProbe"), "syntax.token.CompileTokens.scan")
    matches(public, options, check)
    out = [header("ParserCalls\nimport LexerCalls\nimport PrepareInputProbe\nimport ProgramEvaluation",
                  "CompileExtract")]
    callback = "program.parse_input.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3Environment" \
               "TupleShared4SliceArcStrShared5SliceShapeShared6SliceValidHostFunction"
    def closure(src, base, inst):
        return (src, [base, inst + ".call_once", inst])

    utf8 = ".Insts.CoreOpsFunctionFnOnceTupleUtf8ErrorDiagnostic"
    error = ".Insts.CoreOpsFunctionFnOnceTupleDiagnosticDiagnostic"
    label = check + ".closure"
    parse = "program.parse_input.closure"
    parts = [(public, ["core.option.Option.map_or", "core.option.OptionShared0T.cloned", "Shared0Slice.Insts.CoreDefaultDefault.default",
                       arc + ".new", from_str + ".from", from_str, own + ".call_once", own, config,
                       config + ".Insts.CoreDefaultDefault.default", clone, record + ".new"]),
             (options, ["core.bool.Bool.then_some", "core.str.Str.is_empty", "compile_options.MAX_SOURCE_ID_BYTES",
                        "compile_options.initial_span", label, label + ".Insts.CoreOpsFunctionFnTupleDiagnostic.call"]),
             closure(options, label + "_1", label + "_1" + utf8),
             closure(options, label + "_2", label + "_2" + utf8),
             (options, [check]),
             closure(public, parse, parse + error),
             closure(public, parse + "_1", callback),
             closure(public, parse + "_2", parse + "_2" + error),
             (public, ["program.ParsedExpression", "program.ParsedExpression.compile", "program.parse_input",
                       "environment.Environment.parse", "environment.Environment.compile_with_options", "environment.Environment.compile",
                       "program.Program.impl.source"])]
    substitutions = {
        "program.Program.impl.source": "program.read_source",
        "program.SourceRecord.new": "program.new_record",
        "syntax.token.CompileTokens.scan": "LexerExtract.scan",
        "syntax.parser.parse_declared": "AtomExtract.syntax.parser.parse_declared",
        "core.str.Str.as_bytes": "LexerExtract.core.str.Str.as_bytes",
        "core.str.error.Utf8Error": "feelite.core.str.error.Utf8Error",
        "core.str.converts.from_utf8": "feelite.core.str.converts.from_utf8",
        "compile_options.MAX_SOURCE_BYTES": "AtomExtract.compile_options.MAX_SOURCE_BYTES",
        "alloc.string.String": "feelite.alloc.string.String",
        "diagnostic.Span": "feelite.diagnostic.Span",
        diagnostic + ".at_source": "ProgramExtract.diagnostic.Diagnostic.at_source",
        diagnostic: "feelite.diagnostic.Diagnostic",
        arc: "feelite.alloc.rcs.arc.Arc",
        arc + ".Insts.CoreOpsDerefDeref.deref": "ProgramExtract." + arc + ".Insts.CoreOpsDerefDeref.deref",
        arc + ".new": "newArc",
        "host_callbacks.ValidHostFunction": "AtomExtract.host_callbacks.ValidHostFunction",
        "host_shapes.Shape": "AtomExtract.host_shapes.Shape",
        "program.Program": "ProgramExtract.program.Program",
        record: "ProgramExtract.program.SourceRecord",
        "environment.Environment": "ProgramExtract.environment.Environment",
        clone + ".clone": "PrepareInputExtract.environment.Environment.Insts.CoreCloneClone.clone",
        arc + ".Insts.CoreConvertAsRef.as_ref": "PrepareInputExtract." + arc + ".Insts.CoreConvertAsRef.as_ref",
        "syntax.ast.Expr": "OutcomeCall.syntax.ast.Expr",
        "syntax.ast.ParsedTree": "OutcomeCall.syntax.ast.ParsedTree",
        "environment.Environment.parse": "program.parse",
        "environment.Environment.compile": "program.compile",
        "environment.Environment.compile_with_options": "program.compile_with_options",
        lower: "LinearExtract." + lower,
        clone: "cloneEnvironment",
    }
    keys = sorted(substitutions, key=len, reverse=True)
    subst = re.compile(r"\b(?:" + "|".join(map(re.escape, keys)) + r")\b")
    for src, names in parts:
        for name in names:
            part = get(src, name)
            if part.startswith("axiom ") and name not in (
                    "core.option.Option.map_or", "core.option.OptionShared0T.cloned", "core.bool.Bool.then_some",
                    "Shared0Slice.Insts.CoreDefaultDefault.default", arc + ".new", from_str + ".from",
                    own + ".call_once", clone + ".clone", "core.str.Str.is_empty"):
                raise ValueError("Missing compile definition: " + name)
            if name in (label + ".Insts.CoreOpsFunctionFnTupleDiagnostic.call",
                        label + "_1" + utf8 + ".call_once", callback + ".call_once"):
                part = part.replace("(c : ", "(_c : ", 1)
            if name in (label + "_1" + utf8 + ".call_once", label + "_2" + utf8 + ".call_once"):
                part = part.replace("(tupled_args : ", "(_tupled_args : ", 1)
            part = subst.sub(lambda m: substitutions[m.group()], part)
            if name == "program.parse_input":
                old = "let a1 ← program.new_record a source_id1"
                if part.count(old) != 1:
                    raise ValueError("Unexpected compiler source record call")
                part = part.replace(old, "let a1 ← CompileExtract.program.new_record a source_id1")
            out.append(copied(src, name, part))
    return out + ["end CompileExtract\nend\n"]


def read_body(cursor, source):
    table = "syntax.token.CompileTokens"
    main = table + ".read"
    token = "syntax.token.Token"
    closure = main + ".closure"
    call = closure + ".Insts.CoreOpsFunctionFnOnceTupleShared1Token"
    shared(cursor, source, "diagnostic.Span", token + "Kind", token, table)
    if get(source, "syntax.ast.Op") != "axiom syntax.ast.Op : Type":
        raise ValueError("Unexpected token operator")
    part = get(source, main)
    if arrow_type(main, part) != f"{table} → Std.Usize → {table} → Result {token}":
        raise ValueError("Unexpected read inputs")
    common = f"""def {main}
  (self : {table}) (index : Std.Usize) : Result {token} :=
  {main}Shared self index self"""
    matches(cursor, common, main)
    names = (closure, call + ".call_once", call)
    if not all(get(source, name).startswith(("def ", "def\n")) for name in names):
        raise ValueError("Expected token fallback definitions")
    return [*(copied(source, name, get(source, name))
              for name in ("core.option.Option.unwrap_or_else", "core.slice.Slice.last", *names)),
            copied(source, main, part.replace("def " + main, "def " + main + "Shared", 1)), common]


def link(root, path):
    def probe(name):
        return (root / name / (name + ".lean")).read_text()

    literal = probe("LiteralProbe")
    domain = probe("NumberDomainProbe")
    if path.name == "LiteralCalls.lean":
        parts = digits(literal, domain)
    elif path.name == "AtomCalls.lean":
        parts = atom(probe("AtomProbe"), literal, domain, probe("OutcomeProbe"), probe("CursorProbe"))
        cursor = probe("CursorProbe")

        def copy(src, name):
            return copied(src, name, get(src, name))
        pos = parts.index(copy(cursor, "syntax.token.CompileTokens.read"))
        parts[pos:pos + 1] = read_body(cursor, probe("ReadProbe"))
        declared = probe("DeclaredProbe")
        extent = "syntax.parser.ParseExtent"
        if get(cursor, extent) != "axiom " + extent + " : Type":
            raise ValueError("Expected opaque parse extent")
        if not get(declared, extent).startswith("inductive "):
            raise ValueError("Missing parse extent definition")
        parts[parts.index(copy(cursor, extent))] = copy(declared, extent)
        parts[0] = header("LiteralCalls\nimport OutcomeCalls\nimport PrepareInputProbe", "AtomExtract")
        parts.insert(1, copy(probe("OptionsProbe"), "compile_options.MAX_SOURCE_BYTES"))
        for key in ("host_callbacks.ValidHostFunction", "host_shapes.Shape"):
            shared(cursor, probe("PrepareInputProbe"), key)
            if get(cursor, key) != "axiom " + key + " : Type":
                raise ValueError("Expected opaque type " + key)
            parts[parts.index(copy(cursor, key))] = f"abbrev {key} := PrepareInputExtract.{key}"
    elif path.name == "PlainCalls.lean":
        parts = plain_body(probe, (root / "BinaryProbe" / "BinaryCalls.lean").read_text())
    elif path.name == "ReferenceCalls.lean":
        parts = reference_body(probe)
    elif path.name == "ParserCalls.lean":
        parts = parse_body(probe)
    elif path.name == "LinearCompileCalls.lean":
        parts = public_body(probe)
    elif path.name == "WidthCalls.lean":
        parts = width(probe("WidthProbe"))
    elif path.name == "LexerCalls.lean":
        shared(probe("LexerProbe"), probe("HeadProbe"), "syntax.token.unsupported")
        parts = lexer(probe("LexerProbe"), probe("WidthProbe"), probe("AtomProbe"),
                      probe("ExponentProbe"), probe("TextPredicateProbe"), literal,
                      probe("TriviaProbe"), probe("ScanProbe"), probe("CursorProbe"), probe("OutcomeProbe"))
    else:
        raise ValueError(path)
    path.write_text("\n\n".join(parts))


if __name__ == "__main__":
    link(*map(Path, sys.argv[1:]))
