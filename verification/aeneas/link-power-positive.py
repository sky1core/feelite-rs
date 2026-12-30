# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import sys

pretty, lean = map(Path, sys.argv[1:])
llbc = pretty.read_text()
constructor = "pub fn feelite_decnum::positive_decimal::{PositiveDecimal}::new("
if llbc.count(constructor) != 1:
    raise ValueError("Unexpected positive decimal constructor")
body = llbc.split(constructor, 1)[1].split("\n}", 1)[0]
if not all(body.count(part) == 1 for part in (
    "let mut _2: bool;", "_2 = const false", "_2 = ~(move _4)",
    "_0 = then_some<PositiveDecimal>", "](move _2, move _6)",
)):
    raise ValueError("Expected the Boolean then_some argument of PositiveDecimal::new")
source = lean.read_text()
start = source.index("def feelite_decnum.positive_decimal.PositiveDecimal.new\n")
end = source.index("\n\n", start)
body = source[start:end]
binding = "let b ←\n    if value.negative"
if body.count(binding) != 1 or not body.endswith("ok (¬ b1)\n  core.bool.Bool.then_some b value"):
    raise ValueError("Unexpected Lean positive decimal constructor")
typed = body.replace(binding, "let b : Bool ←\n    if value.negative")
lean.write_text(source[:start] + typed + source[end:])
