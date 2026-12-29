# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import re
import sys

from aeneas_declarations import declarations


def blocks(s):
    body = s[s.index("/-- "):]
    for part in re.split(r"(?=^/-- )", body, flags=re.M):
        if not part:
            continue
        result = re.search(r"(?m)^(?:@\[.*?\] )?(?:def|axiom|structure|inductive)\s+(\S+)", part)
        if not result:
            raise ValueError(part[:145])
        yield result[1], part.rstrip()


source, render, numbers, output = map(Path, sys.argv[1:])
text = source.read_text()
model = declarations(numbers.read_text())
shared = dict(blocks(render.read_text()))
kept = []
seen = set()
for name, block in blocks(text):
    if name == "core.char.methods.Char.codepoint":
        if not block.endswith("axiom core.char.methods.Char.codepoint : Char → Result Std.Usize"):
            sys.exit("Unexpected JSON character cast")
        kept.append("""def codepoint (c : Char) : Result Std.Usize :=
  .ok (Std.Usize.ofNatCore c.toNat (by
    have v := c.valid
    unfold UInt32.isValidChar Nat.isValidChar at v
    unfold Char.toNat
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega))""")
        seen.add(name)
        continue
    if name not in shared and name not in model:
        kept.append(block)
        continue
    if block != shared.get(name) and block != model.get(name):
        sys.exit(f"Different JSON dependency: {name}")
    seen.add(name)
needed = {"core.char.methods.Char.codepoint", "number.Number", "value.Value", "value.Entry", "value.Value.layout",
          "number.decimal_text.PlainDecimal", "number.decimal_text.render_number",
          "number.decimal_text.PlainDecimal.as_bytes", "diagnostic.Diagnostic"}
if not needed <= seen:
    sys.exit(f"Missing JSON dependencies: {sorted(needed - seen)}")
text = """import RenderCalls

open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
noncomputable section

namespace JsonExtract

open feelite RenderExtract

""" + "\n\n".join(kept) + "\n"
text = text.replace("core.char.methods.Char.codepoint", "codepoint")
text = re.sub(r"(?<![.\w])number\.(?=(?:Number|decimal_text)\b)", "feelite.number.", text)
text = re.sub(r"(?<![.\w])value\.(?=(?:Value|Collection|Entry)\b)", "RenderExtract.value.", text)
text = text.replace("← value.ValueLayout.check_size", "← JsonExtract.value.ValueLayout.check_size")
output.write_text(text)
