from pathlib import Path
import re
import sys

def link(src):
    start, end = "namespace feelite_decnum\n", "end feelite_decnum\n"
    if src.count(start) != 1 or src.count(end) != 1:
        raise ValueError("Expected one original module namespace")
    i, j = src.index(start), src.index(end)
    declarations = re.split(r"(?=^/-- )", src[i + len(start):j], flags=re.M)
    if len([d for d in declarations if d.strip()]) != 48:
        raise ValueError("Expected 48 extracted declarations")
    names = (
        "core.option.Option.map_or",
        "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition",
        "core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT",
        "core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT",
        "Uint256",
        "div_word.div_word_in_place",
        "decimal_limb.Uint256.split_decimal_blocks.BASE",
        "fixed_decimal_coefficient.coefficient_into_decimal_loop.body",
        "fixed_decimal_coefficient.coefficient_into_decimal_loop",
    )
    sel = []
    for name in names:
        pattern = rf"^(?:axiom|def|impl_def)\s+{re.escape(name)}(?:\s|$)"
        found = [d for d in declarations if re.search(pattern, d, re.M)]
        if len(found) != 1:
            raise ValueError(f"Expected one declaration for {name}, found {len(found)}")
        sel.append(found[0].strip())
    first = [k for k, d in enumerate(declarations)
             if re.search(r"^def payload\.integer_words\.closure_1\s", d, re.M)]
    last = [k for k, d in enumerate(declarations)
            if re.search(r"^def payload\.integer_words\s+\(words", d, re.M)]
    if len(first) != 1 or len(last) != 1:
        raise ValueError("Expected a unique payload.integer_words declaration range")
    a, b = first[0], last[0]
    payload = [d.strip() for d in declarations[a:b+1]]
    if len(payload) != 9:
        raise ValueError(f"Expected 9 integer_words declarations, found {len(payload)}")
    if "axiom div_word.div_word_in_place" not in sel[5]:
        raise ValueError("Expected the unchanged opaque word-division dependency")
    return (src[:i] + "namespace PowerWriter.feelite_decnum\n\n"
        + "\n\n".join(sel[:4] + payload + sel[4:]) + "\n\nend PowerWriter.feelite_decnum\n")

if __name__ == "__main__":
    source, output = map(Path, sys.argv[1:])
    output.write_text(link(source.read_text()))
