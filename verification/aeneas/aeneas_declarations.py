# SPDX-License-Identifier: Apache-2.0
import os
from pathlib import Path
import re

def regenerated_models(script):
    return Path(os.environ["FEELITE_REGENERATION_MODELS"]) if "FEELITE_REGENERATION_MODELS" in os.environ else Path(script).resolve().parent


ATTRIBUTES = re.compile(r'@\[(?:"[^"]*"|\[(?:"[^"]*"|[^]"[])*\]|[^]"[])*\]')
DECLARATION_PREFIX = rf"(?m)^(?:{ATTRIBUTES.pattern}[ \t]+)?"
KEYWORD = re.compile(DECLARATION_PREFIX + r"((?:(?:private|protected|noncomputable|partial|unsafe) )*"
                     r"(?:def|axiom|inductive|structure|class|opaque|abbrev|instance|theorem|"
                     r"impl_def)\b)")
NAME = re.compile(DECLARATION_PREFIX + r"(?:noncomputable )?"
                  r"(?:def|axiom|inductive|structure|impl_def|abbrev|theorem)(?:\n  | )(\S+)")
RECORD = re.compile(r'(?ms)^(/--\s*(?:Trait implementation: |Trait declaration: )?\[\w+::.*?-/)\n'
                    rf'({ATTRIBUTES.pattern})?')
EXTRACTOR = re.compile(r'\b(rust_(?:fun|const|type|trait_impl|trait))\s+("[^"]*")((?:\s*\([^()]*\))*)')
DOCUMENTED = re.compile(r'/--\s*(?:Trait implementation: |Trait declaration: )?\[\w+::')
TOKEN = re.compile(r'«[^»]*»|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\\\'])\'|[^\W\d][\w.\'!?]*|\d+|:=|\S')
WORDS = {"def", "axiom", "structure", "inductive", "abbrev", "opaque", "instance", "theorem", "class", "where", "fun",
         "let", "in", "do", "if", "then", "else", "match", "with", "return", "Type", "Prop", "Sort", "extends",
         "deriving", "by", "have", "show", "from", "partial", "unsafe", "private", "protected", "noncomputable",
         "mutual", "termination_by", "decreasing_by", "for", "mut", "unless", "λ"}


def record_key(match):
    """The extractor record of a `RECORD` match: its documentation comment and the names and Rust paths of the
    extractor attributes that follow it."""
    return "\n".join([match[1], *(f"{name} {path}" for name, path, _ in EXTRACTOR.findall(match[2] or ""))])


def recorded_declaration(text, match):
    """The declaration that follows the `RECORD` match in `text`, without attributes, up to the next blank line or
    the next line that ends or opens a namespace or section."""
    rest = text[match.end():].lstrip()
    while head := ATTRIBUTES.match(rest):
        rest = rest[head.end():].lstrip()
    return re.split(r"\n\n|\n(?=(?:end|namespace|section)\b)", rest, maxsplit=1)[0].rstrip()


def skeleton(declaration):
    """The tokens of a declaration with each name replaced by `_`: the keywords, symbols and literals that a copy
    keeps when it only names other declarations."""
    return tuple("def" if token == "impl_def" else
                 token if token in WORDS or not re.match(r"[^\W\d]|«", token) else "_"
                 for token in TOKEN.findall(declaration))


def declarations(text):
    """The declarations of an Aeneas output by name: each starts at its documentation comment, or after a blank
    line when a script wrote it without its extractor record."""
    body = text[text.index("\n/--") + 1:]
    found = {}
    for part in body.split("\n/--"):
        part = part if part.startswith("/--") else "/--" + part
        part, *after = re.split(r"(?m)^(?:end|namespace) ", part)
        if any(KEYWORD.search(rest) for rest in after):
            raise ValueError(f"declaration without a documentation comment after:\n{part[:200]}")
        first, *paragraphs = part.rstrip().split("\n\n")
        blocks = [first]
        for paragraph in paragraphs:
            if KEYWORD.search(paragraph):
                blocks.append(paragraph)
            else:
                blocks[-1] += "\n\n" + paragraph
        for block in blocks:
            if len(KEYWORD.findall(block)) != 1:
                raise ValueError(f"expected one declaration in:\n{block[:200]}")
            match = NAME.search(block)
            if not match:
                raise ValueError(f"no declaration name in:\n{block[:200]}")
            if match.group(1) in found:
                raise ValueError(f"duplicate declaration: {match.group(1)}")
            found[match.group(1)] = block
    return found


def records(text):
    """The extractor record of each declaration that has one, with the declaration that follows it."""
    return [(record_key(match), recorded_declaration(text, match)) for match in RECORD.finditer(text)]


def copied(raw, name, code):
    """The copy `code` that a script writes of the declaration `name` of the Aeneas output `raw`, preceded by
    the extractor record of that declaration, so that the copy keeps its Rust path. A copy may only name other
    declarations: a declaration that a script writes or changes otherwise has no record."""
    found = []
    for match in RECORD.finditer(raw):
        rest = raw[match.end():].lstrip()
        head = KEYWORD.match(rest)
        if head and rest[head.end():].split(None, 1)[0] == name:
            found.append(match)
    if len(found) != 1:
        raise ValueError(f"Expected one extractor record of {name}, found {len(found)}")
    plain = code
    while head := ATTRIBUTES.match(plain):
        plain = plain[head.end():].lstrip()
    if skeleton(plain) != skeleton(recorded_declaration(raw, found[0])):
        raise ValueError(f"The copy of {name} differs from the extracted declaration in more than names")
    doc, block = found[0][1], found[0][2] or ""
    attributes = ", ".join(" ".join([name, path, *arguments.split()])
                           for name, path, arguments in EXTRACTOR.findall(block))
    if attributes:
        head = ATTRIBUTES.match(code)
        code = (code[:head.end() - 1] + ", " + attributes + code[head.end() - 1:] if head
                else f"@[{attributes}]\n{code}")
    return doc + "\n" + code


def recorded(text, code):
    """The declaration `code` of `text` with the documentation comment and attributes directly before it."""
    end = text.index(code)
    start = text.rindex("/--", 0, end)
    if "\n\n" in text[start:end]:
        raise ValueError(f"No documentation comment directly before {code[:90]}")
    return text[start:end + len(code)]


def unrecorded(text, code):
    """`text` without the extractor record of the declaration `code`, which a script writes or changes: the
    documentation comment and the extractor attributes directly before it, if any, keeping its other attributes."""
    end = text.index(code)
    start = text.rfind("/--", 0, end)
    block = text[start:end + len(code)]
    match = RECORD.match(block) if start >= 0 and "\n\n" not in text[start:end] else None
    if not match:
        return text
    if text.count(block) != 1:
        raise ValueError(f"Expected one extractor record directly before {code[:90]}")
    return text.replace(block, without_record(block, match))


def without_record(text, match):
    """`text` without the extractor record `match`, a `RECORD` match in it, keeping the other attributes."""
    kept = [" ".join(part.split()) for part in EXTRACTOR.sub("", (match[2] or "@[]")[2:-1]).split(",")
            if part.strip()]
    return text[:match.start()] + (f"@[{', '.join(kept)}]\n" if kept else "") + text[match.end():].lstrip()


def rewritten(block, code, new):
    """The declaration block `block` with its declaration `code` replaced by a script's rewrite `new`: the block keeps
    its extractor record only when the rewrite changes names alone."""
    if skeleton(new) != skeleton(code) and RECORD.match(block):
        block = unrecorded(block, code)
    return block.removesuffix(code) + new


def unrecorded_changes(original, text):
    """`text`, a script's rewrite of the Lean file `original` that takes its extractor records from `original`, without
    each record that `original` does not have before a declaration that differs from the one after it in `text` in
    names only."""
    kept = {}
    for record, declaration in records(original):
        kept.setdefault(record, set()).add(skeleton(declaration))
    for match in reversed(list(RECORD.finditer(text))):
        if skeleton(recorded_declaration(text, match)) not in kept.get(record_key(match), set()):
            text = without_record(text, match)
    return text


def statement(block):
    """A declaration without its documentation comment and attributes."""
    return block[KEYWORD.search(block).start(1):]


def statements(text):
    text = re.sub(r"(?m)^(@\[[^\n]*?\]) (def |axiom )", r"\1\n\2", text)
    return {name: statement(block) for name, block in declarations(text).items()}


def opaque_product(block):
    kind, name, *_ = statement(block).split(None, 2)
    if kind not in {"axiom", "opaque"}:
        return False
    record = RECORD.match(block)
    prefixes = ("feelite::", "feelite_decnum::")
    if not record:
        raise ValueError(f"Opaque declaration has no extractor record: {name}")
    if re.match(r"/-- (?:Trait implementation: |Trait declaration: )?\[(?:feelite|feelite_decnum)::",
                record[1]):
        return True
    return any(path.strip('"').startswith(prefixes)
               for _, path, _ in EXTRACTOR.findall(record[2] or ""))


def arrow_type(name, body):
    head, sep, _ = body.partition(":=")
    head = " ".join(head.split())
    pattern = rf"def {re.escape(name)} ((?:\(\w+ : [^()]+\) )*): (.+)"
    match = re.fullmatch(pattern, head)
    if not sep or not match:
        raise ValueError(f"Unexpected Decnum definition of {name}")
    inputs = re.findall(r"\(\w+ : ([^()]+)\)", match[1])
    return " → ".join([*inputs, match[2]])
