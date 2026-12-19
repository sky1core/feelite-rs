# SPDX-License-Identifier: Apache-2.0
import json
import re
import sys
from collections import Counter
from pathlib import Path


def check(condition, message):
    if not condition:
        raise SystemExit(f"Verus suite: {message}")


def rust_code(text):
    """Mask literals and comments, retaining code offsets and line breaks.

    Expanded Verus for-loops contain diagnostic strings showing attributes
    which must remain forbidden as Rust tokens. Quotes in character literals,
    raw strings and nested comments must not change where a string ends.
    """
    noncode = re.compile(
        r'//|/\*|(?:br|cr|r)(?P<hashes>\#*)"|(?:b|c)?"'
        r"|b?'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]+\}|[^\r\n])|[^\\'\r\n])'"
    )
    parts = []
    end = 0
    while match := noncode.search(text, end):
        start = match.start()
        parts.append(text[end:start])
        end = match.end()
        if match[0] == "//":
            newline = text.find("\n", end)
            end = len(text) if newline < 0 else newline
        elif match[0] == "/*":
            depth = 1
            while depth:
                delimiter = re.search(r"/\*|\*/", text[end:])
                check(delimiter is not None, "unterminated Rust block comment")
                end += delimiter.end()
                depth += 1 if delimiter[0] == "/*" else -1
        elif match["hashes"] is not None:
            delimiter = '"' + match["hashes"]
            closing = text.find(delimiter, end)
            check(closing >= 0, "unterminated Rust raw string")
            end = closing + len(delimiter)
        elif match[0].endswith('"'):
            while end < len(text) and text[end] != '"':
                end += 2 if text[end] == "\\" else 1
            check(end < len(text), "unterminated Rust string")
            end += 1
        parts.append(re.sub(r"[^\n]", " ", text[start:end]))
    parts.append(text[end:])
    return "".join(parts)


def check_source(source, sources, root, crate_name):
    text = source.read_text()
    code = rust_code(text)
    check(not re.search(r"verus_keep_ghost_body|verus_only", code),
          f"verification-only cfg named in {source}")
    check(not re.search(
        r"\binternal\b|unerased_proxy|\bencoded_const\b|VERUS_UNERASED_PROXY",
        code,
    ), f"Verus-generated marker written in {source}")
    # Ghost code the erased compilation drops must not include an unlisted
    # source. The one existing core data include is an unconditional first
    # item with a fixed literal path, and its target must also be inspected.
    includes = list(re.finditer(r"\binclude\b", code))
    if includes:
        host = root / "core/src/eval/regex/unicode_tables.rs"
        data = host.with_name("unicode_tables_data.rs")
        statement = 'include!("unicode_tables_data.rs");'
        check(
            crate_name == "feelite" and source == host and len(includes) == 1
            and not code[:includes[0].start()].strip()
            and text.startswith(statement, includes[0].start())
            and data in sources,
            f"include macro other than the recorded Unicode data include in {source}",
        )
    check("rustc_" not in code, f"rustc attribute named in {source}")


def check_termination(vir):
    # In the pinned VIR, assume_termination belongs to each Loop expression,
    # not to functions. A crate without verified loops has no such field.
    # The pretty-printer may wrap after '(' depending on source path length.
    loops = len(re.findall(r"\(\s*>\s+Loop\b", vir))
    values = re.findall(r":assume_termination\s+([^\s()]+)", vir)
    check(len(values) == loops, f"{len(values)} loop termination flags for {loops} loops")
    check(set(values) <= {"false"}, f"assume_termination: {sorted(set(values))}")
    for flag in ("exec_allows_no_decreases_clause", "exec_assume_termination"):
        values = set(re.findall(rf":{flag}\s+([^\s()]+)", vir))
        check(values == {"false"}, f"{flag}: {sorted(values)}")


def check_vir(vir, crate):
    check_termination(vir)
    proxies = re.findall(rf':proxy\s+\(\s*@\s+"[^"]*"\s+({crate}[^\s)]+)', vir)
    check(not proxies, "unexpected trusted crate specifications: " + ", ".join(proxies))
    check(not re.search(
        rf"\(\s*Datatype\s+:name\s+\(\s*Dt\s+Path\s+{crate}[^\s)]+\s*\)"
        r"(?:(?!\(\s*Datatype\s+:name).)*?:transparency\s+\(\s*DatatypeTransparency\s+Never\s*\)",
        vir, re.S,
    ), "unexpected trusted crate type")
    verified = {
        path for path in re.findall(
            rf"\(\s*(?:Function\s+:name\s+\(\s*Fun\s+:path|Datatype\s+:name\s+\(\s*Dt\s+Path)\s+({crate}[^\s)]+)\s*\)",
            vir,
        )
    }
    check(bool(verified), "no verified items in the VIR log")
    spec = set()
    for function in re.split(r"(?=\(\s*Function\s+:name\s)", vir)[1:]:
        found = re.match(
            r"\(\s*Function\s+:name\s+\(\s*Fun\s+:path\s+([^\s)]+)\s*\).*?:owning_module\s+\S+\s+:mode\s+(\w+)",
            function, re.S,
        )
        if found and found[2] == "Spec":
            spec.add(found[1])
    # An implementation of a trait outside verus! is not verified, and Verus
    # relies on the trait's contract for it.
    traits = {
        trait
        for implementation, trait in re.findall(rf"\(\s*trait_impl\s+({crate}[^\s)]+)\s+([^\s)]+)\s*\)", vir)
        if not re.fullmatch(
            r".*::impl_fndef&%(Fn|FnMut|FnOnce) core::ops::function::\1", f"{implementation} {trait}"
        )
    }
    unexpected = traits - {
        "core::clone::Clone", "core::clone::TrivialClone", "core::marker::Copy",
        "core::marker::StructuralPartialEq", "core::cmp::PartialEq", "core::cmp::Eq",
        "core::fmt::Debug",
    }
    check(not unexpected, "unexpected trait implementation: " + ", ".join(sorted(unexpected)))
    return verified, spec


def main():
    out, version, module = Path(sys.argv[1]), sys.argv[2], sys.argv[3]
    crate_name = sys.argv[4] if len(sys.argv) > 4 else "feelite_decnum"
    inventories = {
        "feelite_decnum": "verus-functions.tsv",
        "feelite": "verus-core-functions.tsv",
    }
    check(crate_name in inventories, f"unexpected crate {crate_name!r}")
    report = json.loads((out / "verus.json").read_text())
    check(report["verus"]["version"] == version, "unexpected Verus version")
    results = report["verification-results"]
    for key, value in {
        "errors": 0,
        "encountered-error": False,
        "encountered-vir-error": False,
        "is-verifying-entire-crate": not module,
    }.items():
        check(results.get(key) == value, f"{key}: {results.get(key)!r}, expected {value!r}")
    check(results["verified"] > 0, "no obligations verified")
    diagnostics = (out / "verus.log").read_text()
    check(not re.search(r"(?m)^(warning|error)(?:\[|:)", diagnostics), "unexpected diagnostic")
    vir = (out / ".verus-log/crate-simple.vir").read_text()
    crate = crate_name + "::"
    verified, spec = check_vir(vir, crate)
    expansion_log = (out / "expanded.log").read_text()
    check(not expansion_log, "unexpected expansion diagnostic:\n" + expansion_log)
    expanded = rust_code((out / "expanded.rs").read_text())
    # A compiler feature beyond these, such as macro_metavar_expr_concat, lets
    # a macro assemble the names the source checks below look for. Each of the
    # two compilations writes each line once.
    inner = Counter(line.strip() for line in re.findall(r"(?m)^.*#!\s*\[.*$", expanded))
    fixed = Counter({line: 2 for line in (
        "#![feature(prelude_import)]", "#![forbid(unsafe_code)]", "#![feature(proc_macro_hygiene)]",
        "#![allow(internal_features)]", "#![allow(unused_features)]",
        "#![feature(stmt_expr_attributes)]", "#![feature(box_patterns)]",
        "#![feature(negative_impls)]", "#![feature(rustc_attrs)]", "#![feature(unboxed_closures)]",
        "#![feature(register_tool)]", "#![feature(tuple_trait)]",
        "#![feature(custom_inner_attributes)]", "#![feature(try_trait_v2)]",
        "#![register_tool(verus)]", "#![register_tool(verifier)]", "#![register_tool(verusfmt)]",
    )})
    check(inner == fixed, "inner attributes in expanded source differ from the fixed ones: "
          f"extra {sorted((inner - fixed).elements())}, missing {sorted((fixed - inner).elements())}")
    trust = sorted(set(re.findall(
        r"\b(external_body|external_fn_specification|external_type_specification"
        r"|external_trait_specification|external_trait_extension|external_trait_blanket"
        r"|external_trait_private_bound|external_derive|assume_specification"
        r"|assume_termination|exec_allows_no_decreases_clause"
        r"|externals_available_without_declaration"
        r"|tracked_swap_primitive|tracked_take_option_primitive)\b",
        expanded,
    )))
    check(not trust, "trust attribute name in expanded source: " + ", ".join(trust))
    attributes = set(re.findall(r"#!?\[\s*verifier\s*(?:::|\()\s*(?:r#)?(\w+)", expanded))
    for outer, inner in re.findall(
        r"#!?\[\s*verus\s*::\s*(?:r#)?(\w+)(?:\s*\(\s*(?:r#)?(\w+))?", expanded
    ):
        attributes.add(inner if outer == "internal" else "verus::" + outer)
    unknown = attributes - {
        "verify", "proof_block", "type_invariant", "external", "closed", "encoded_const",
        "exec", "open", "proof", "reveal_fn", "spec", "trigger", "unerased_proxy",
        "uses_unerased_proxy", "verus_macro",
        # Observed in the pinned macro expansion of broadcast proofs, the
        # verified iterator loop and ghost local declarations. None disables
        # verification/termination.
        "allow_complex_invariants", "auto_decreases", "auto_loop_ensures", "auto_trigger",
        "broadcast_forall", "broadcast_use_reveal", "custom_err", "for_loop", "infer_proph",
        "item_broadcast_use", "loop_isolation_boundary", "prophetic", "unwrapped_binding",
    }
    check(not unknown, "unexpected Verus attribute in expanded source: " + ", ".join(sorted(unknown)))
    # Verus enables rustc_attrs. rustc_diagnostic_item gives a crate item a
    # name Verus resolves to a vstd item.
    rustc = re.findall(r"(?m)^.*\brustc_.*$", expanded)
    check(set(rustc) <= {"#![feature(rustc_attrs)]"},
          "rustc attribute in expanded source: " + "; ".join(sorted(set(rustc))))
    externals = len(re.findall(r"#!?\[\s*verifier\s*(?:::|\()\s*(?:r#)?external\b", expanded))
    generated = [
        group for group in re.findall(
            r"((?:#\[[^\]]*\]\s*)+)(?:pub(?:\([^)]*\))?\s+)?const\s", expanded
        )
        if re.search(r"#\[verifier::external\]", group)
        and re.search(r"#\[verus::internal\(uses_unerased_proxy\)\]", group)
    ]
    check(externals == len(generated), "external item other than a constant generated by verus!")
    # verus! alone writes the markers that pair such a constant with the proxy
    # function Verus verifies in its place.
    sources = {
        Path(path.replace("\\ ", " ")).resolve()
        for path in re.findall(r"^(/.+):$", (out / "deps.d").read_text(), re.M)
    }
    check(bool(sources), "no source files recorded")
    # deps.d lists the files of the erased compilation. Only these two cfg
    # names are set in the verified compilation alone.
    root = Path(__file__).resolve().parent.parent
    for source in sorted(sources):
        check_source(source, sources, root, crate_name)
    # Verus names an item by the names of its enclosing items, without rustc's
    # numbers that tell items of one name apart and without telling function,
    # constant and module names apart, and looks functions and types up by
    # that name.
    hir_log = (out / "hir.log").read_text()
    check(not hir_log, "unexpected HIR diagnostic:\n" + hir_log)
    compilations = re.split(r"(?m)^(?=DefId\(0:0 ~ )", (out / "hir.txt").read_text())[1:]
    check(len(compilations) == 2, f"{len(compilations)} HIR listings, expected 2")
    # The verified compilation is listed first; the erased one drops some
    # spec functions.
    for index, listing in enumerate(compilations):
        items = {}
        for raw in dict(re.findall(
            rf"^DefId\((\d+:\d+) ~ {crate_name}\[[0-9a-f]+\]((?:::[^\s)]+)*)\) => ", listing, re.M
        )).values():
            segments = []
            for segment in raw.split("::")[1:]:
                special = re.fullmatch(r"\{(\w+)(?:#(\d+))?\}", segment)
                if special is None:
                    segments.append(re.sub(r"#\d+$", "", segment))
                elif special[1] in ("use", "constant"):
                    segments = None
                    break
                elif special[1] in ("impl", "closure"):
                    segments.append(("impl&%" if special[1] == "impl" else "closure%") + (special[2] or "0"))
                else:
                    check(False, f"unexpected HIR path segment {segment}")
            if segments is not None:
                items.setdefault(crate + "::".join(segments), []).append(raw)
        shared = sorted(path for path, raws in items.items() if len(raws) > 1 and path in verified)
        check(not shared, "Verus path names more than one item: " + ", ".join(shared))
        unnamed = sorted(verified - items.keys() - (spec if index else set()))
        check(not unnamed, f"verified items absent from HIR listing {index + 1}: " + ", ".join(unnamed))
    functions = {name for name in report["func-details"] if name.startswith(crate)}
    check(bool(functions), "no crate functions recorded")
    if not module:
        lines = (Path(__file__).parent / inventories[crate_name]).read_text().splitlines()
        count = int(lines[0])
        expected = set(lines[1:])
        check(len(lines) == len(expected) + 1, "duplicate expected function")
        check(results["verified"] == count, f"verified {results['verified']}, expected {count}")
        check(functions == expected,
              f"function inventory mismatch, missing {sorted(expected-functions)}, "
              f"unexpected {sorted(functions-expected)}")
    print(f"Verus {crate_name}: {results['verified']} obligations, "
          f"{len(functions)} crate functions recorded, trust checks passed")


if __name__ == "__main__":
    main()
