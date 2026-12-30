# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
import re
import sys, pathlib

from aeneas_declarations import regenerated_models
from aeneas_declarations import declarations, rewritten, statement, statements
from exact_arithmetic_repairs import EXCHANGE, STRIP

src, dst = map(pathlib.Path, sys.argv[1:3])
s = src.read_text()
if re.search(r"(?m)^\s*(?:sorry|admit)\s*$", s):
    raise ValueError("PowerStage contains an untranslated body")
for fn in ("decimal_limb.scale_words", "fixed_compare.fixed_parts_order",
           "fixed_exact.normalized.FixedExactDecimal.without_padding"):
    if not re.search(r"(?m)^def\s+" + re.escape(fn) + r"(?=[\s(])", s):
        raise ValueError(f"Expected a generated PowerStage body for {fn}")

standalone = statements(source_path(regenerated_models(__file__), "normalize-words-extracted.lean.in").read_text())
stage = statements(s)
factors = "decimal_factors."
normalization = (
    factors + "strip_word_trailing_zeros",
    factors + "trailing_zero_chunk",
    *(f"{function}{part}" for function in (
        factors + "strip_u64_trailing_zeros", factors + "strip_u128_chunks", STRIP)
      for part in ("_loop.body", "_loop", "")),
    factors + "strip_u128_trailing_zeros",
)
for name in normalization:
    if stage[name] != standalone[name]:
        raise ValueError(f"PowerStage disagrees with the standalone extraction at {name}")

def rep(old, new, count):
    global s
    n = s.count(old)
    if n != count: sys.exit(f"expected {count} occurrence(s), found {n}: {old[:70]!r}")
    s = s.replace(old, new)

def rep_body(old, new, count):
    global s
    blocks = [block for block in declarations(s).values() if old in statement(block)]
    n = sum(statement(block).count(old) for block in blocks)
    if n != count or s.count(old) != count:
        sys.exit(f"expected {count} occurrence(s) in declarations, found {n}: {old[:70]!r}")
    for block in blocks:
        code = statement(block)
        s = s.replace(block, rewritten(block, code, code.replace(old, new)))
P = "rounded_power.rounded_integer_power.closure.Insts."
# The backend's FnOnce structure takes a function to the result, and its FnMut structure a
# function to the result and the next closure state. For the closure that captures the scratch
# slice, the generated call_once also returns the closure state and the generated call_mut
# also returns a backward function; the instances drop them.
rep_body("""  : core.ops.function.FnOnce rounded_power.rounded_integer_power.closure
  rounded_power.Bound rounded_power.RoundedEndpoint := {
  call_once :=
    """ + P + """CoreOpsFunctionFnOnceTupleShared4BoundRoundedEndpoint.call_once
}""", """  : core.ops.function.FnOnce rounded_power.rounded_integer_power.closure
  rounded_power.Bound rounded_power.RoundedEndpoint := {
  call_once := fun c b => do
    let (re, _) ←
      """ + P + """CoreOpsFunctionFnOnceTupleShared4BoundRoundedEndpoint.call_once c b
    ok re
}""", 1)
rep_body("""  call_mut :=
    """ + P + """CoreOpsFunctionFnMutTupleShared4BoundRoundedEndpoint.call_mut
}""", """  call_mut := fun c b => do
    let (re, c1, _) ←
      """ + P + """CoreOpsFunctionFnMutTupleShared4BoundRoundedEndpoint.call_mut c b
    ok (re, c1)
}""", 1)
for old, new in EXCHANGE:
    rep_body(old, new, 1)
# The caller reads the closure state back from convert_bracket.
rep_body("""  rounded_power.Bound → rounded_power.Bound → T0 → Result
    rounded_power.RoundedPower""", """  rounded_power.Bound → rounded_power.Bound → T0 → Result
    (rounded_power.RoundedPower × T0)""", 1)
rep_body("let rp ←\n", "let (rp, _) ←\n", 2)
# Other probes define the same crate names; the proofs import this probe under its own namespace.
rep("\nnamespace feelite_decnum\n", "\nnamespace PowerStage.feelite_decnum\n", 1)
rep("\nend feelite_decnum\n", "\nend PowerStage.feelite_decnum\n", 1)
dst.write_text("\n".join(line.rstrip() for line in s.split("\n")))
