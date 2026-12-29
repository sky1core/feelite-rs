# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import re
import sys

from aeneas_declarations import arrow_type, statements


def typed(text, name, body, view):
    new = name + ".byOp"
    if new in text:
        raise ValueError(f"Duplicate typed operation: {name}")
    changed = re.sub(r"(?<![.\w])" + re.escape(name) + r"(?![.\w])", new, text)
    if changed.replace(new, name) != text:
        raise ValueError(f"Unexpected edit outside {name}")
    definition = body.replace(name, new, 1)
    if changed.count(definition) != 1:
        raise ValueError(f"Expected one body for {name}")
    return changed.replace(definition, definition + "\n\n" + view)


def link(text, prefix, signed):
    code = statements(text)
    radix = prefix + "radix_carry."
    mode = radix + "LimbOp"
    if code[mode].split() != f"inductive {mode} where | Add : {mode} | Subtract : {mode}".split():
        raise ValueError("Unexpected limb operation")
    combine = radix + "combine_equal_width"
    body = code[combine]
    signature = f"Slice Std.U64 → Slice Std.U64 → {mode} → Result (Bool × (Slice Std.U64))"
    if arrow_type(combine, body) != signature:
        raise ValueError("Unexpected extracted limb operation")
    text = typed(text, combine, body, f"""/-- [Limb operation for the subtraction flag of the arithmetic contracts] -/
def {mode}.ofSub (sub : Bool) : {mode} :=
  if sub then .Subtract else .Add

/-- [Equal-width arithmetic with the operation parameter of the contracts] -/
def {combine} (a b : Slice Std.U64) (sub : Bool) :=
  {combine}.byOp a b ({mode}.ofSub sub)""")
    if signed:
        order = "wide.mean.limb_workspace.signed_order"
        words = "wide.mean.limb_workspace.SignedWords"
        if arrow_type(order, code[order]) != f"{words} → {words} → Result (Ordering × {mode})":
            raise ValueError("Unexpected signed order")
        text = typed(text, order, code[order], f"""/-- [Subtraction flag of the signed ordering contract] -/
def {order} (a b : {words}) : Result (Ordering × Bool) := do
  let (cmp, op) ← {order}.byOp a b
  match op with
  | .Add => ok (cmp, false)
  | .Subtract => ok (cmp, true)""")
    return text


if __name__ == "__main__":
    out = Path(sys.argv[1])
    core = "NormalizeReference/NumberDomainProbe"
    for probe in ("ExactArithmeticProbe", "DivisionProbe", "ModuloProbe", core):
        path = out / (probe + ".lean")
        prefix = "feelite_decnum." if probe == core else ""
        path.write_text(link(path.read_text(), prefix, probe == "DivisionProbe"))
