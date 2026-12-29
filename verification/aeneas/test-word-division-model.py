from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

model = Path(__file__).with_name("WordDivisionModel.lean").read_text()
lean = sys.argv[1]

witness = """
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private theorem digitFixture (w r d q n : U64)
    (hr : r.val < d.val) (hn : n.val < d.val)
    (eq : r.val * radix + w.val = q.val * d.val + n.val) :
    divide_limb w r d = .ok (q, n) := by
  obtain ⟨a, b, run, hb, he⟩ := limb_correct w r d hr
  have hd := Nat.zero_lt_of_lt hr
  have unique_div {x y : Nat} (hy : y < d.val) :
      (x * d.val + y) / d.val = x := by
    rw [Nat.mul_comm x, Nat.mul_add_div hd, Nat.div_eq_of_lt hy, Nat.add_zero]
  have ha : a.val = q.val := by
    rw [← unique_div (x := a.val) hb, ← unique_div (x := q.val) hn, ← eq, he]
  have hbn : b.val = n.val := by rw [ha] at he; omega
  rw [UScalar.eq_of_val_eq ha, UScalar.eq_of_val_eq hbn] at run
  exact run

private theorem d10hi : divide_limb 1#u64 0#u64 10#u64 = .ok (0#u64, 1#u64) :=
  digitFixture _ _ _ _ _ (by decide) (by decide) (by decide)
private theorem d10lo : divide_limb 13#u64 1#u64 10#u64 = .ok (1844674407370955162#u64, 9#u64) :=
  digitFixture _ _ _ _ _ (by decide) (by decide) (by decide)
private theorem d10reset : divide_limb 13#u64 0#u64 10#u64 = .ok (1#u64, 3#u64) :=
  digitFixture _ _ _ _ _ (by decide) (by decide) (by decide)
private theorem d1hi : divide_limb 1#u64 0#u64 1#u64 = .ok (1#u64, 0#u64) :=
  digitFixture _ _ _ _ _ (by decide) (by decide) (by decide)
private theorem d1lo : divide_limb 13#u64 0#u64 1#u64 = .ok (13#u64, 0#u64) :=
  digitFixture _ _ _ _ _ (by decide) (by decide) (by decide)

private def probeInput : Slice U64 := Slice.from [13#u64, 1#u64] (by scalar_tac)
"""

def run(text, name, directory):
    path = Path(directory) / (name + ".lean")
    path.write_text(text)
    return subprocess.run([lean, str(path)], text=True, capture_output=True)

def check(run, expected):
    log = run.stdout + run.stderr
    assert run.returncode == expected, log
    if expected == 0:
        assert "warning:" not in log, log
        assert "sorryAx" not in log, log
    else:
        assert re.search(r"error:", log), log

def u64s(n):
    return f"{n}#u64"

def witness_code(inner, outer, valid):
    def pair(data):
        r, words = data
        return f"{u64s(r)}, [{', '.join(map(u64s, words))}]"

    ar, aw = inner
    r, words = outer
    keep = model[:model.index("private theorem divideWords_correct")]
    keep = keep[:keep.index("/-- The hand-written part")] + traversal[
        traversal.index("/-- The hand-written part"):traversal.index("private theorem divideWords_correct")
    ]
    assert ar >= 0
    spec = (len(words) == 2 and
            sum(x * 2**(64*i) for i, x in enumerate(words)) * 10 + r == 2**64 + 13 and r < 10)
    assert spec is valid
    return (
        keep
        + traversal[traversal.index("def divWordModel"):traversal.index("def Euclidean")]
        + witness
        + f"""
private theorem divWordsFixture :
    divideWords probeInput.val 10#u64 = .ok ({pair(inner)}) := by
  simp [probeInput, Slice.from_val, divideWords, Std.bind_ok, d10hi, d10lo, d10reset, d1hi, d1lo]
private theorem divWordFixture :
    divWordModel probeInput 10#u64 =
      .ok ({r}#u64, Slice.from [{', '.join(map(u64s, words))}] (by scalar_tac)) := by
  unfold divWordModel
  rw [divWordsFixture, Std.bind_ok]
  change (if h : {len(aw)} ≤ Usize.max then Result.ok (_, Slice.from [{', '.join(map(u64s, aw))}] h) else Result.fail .panic) = _
  rw [dite_eq_left (by scalar_tac : {len(aw)} ≤ Usize.max)]

private theorem certificate :
    (let q : List Nat := {words}; q.length = 2 ∧
      q.foldr (fun w rest => w + 2^64 * rest) 0 * 10 + {r} = 2^64 + 13 ∧ {r} < 10)
      = {str(valid).capitalize()} := by decide +kernel

end Feelite.WordDivisionModel
"""
    )

cases = [
    ("reset_incoming", "divide_limb word incoming d", "divide_limb word 0#u64 d", (3, [1, 0])),
    ("wrong_divisor", "divide_limb word incoming d", "divide_limb word incoming 1#u64", (0, [13, 1])),
    ("keep_input_word", ".ok (remainder, quo :: higher)", ".ok (remainder, word :: higher)", (9, [13, 1])),
    ("reverse_slots", ".ok (remainder, quo :: higher)", ".ok (remainder, higher ++ [quo])", (9, [0, 1844674407370955162])),
    ("discard_final_remainder", "then .ok (r, Slice.from out h)", "then .ok (0#u64, Slice.from out h)", (0, [1844674407370955162, 0])),
    ("drop_output_word", ".ok (remainder, quo :: higher)", ".ok (remainder, higher)", (9, [])),
]
clean = (9, [1844674407370955162, 0])

with TemporaryDirectory(prefix="word-division-mutants-") as directory:
    traversal = model
    check(run(model, "control", directory), 0)
    check(run(witness_code(clean, clean, True), "control_witness", directory), 0)
    print("control: proof accepted, witness satisfies contract", flush=True)
    for name, original, replacement, observation in cases:
        traversal = model.replace(original, replacement, 1)
        assert traversal != model, name
        check(run(traversal, name, directory), 1)
        check(run(witness_code(clean if name == "discard_final_remainder" else observation, observation, False), name + "_witness", directory), 0)
        print(f"{name}: proof rejected; witness (remainder, quotient) = {observation} violates contract", flush=True)
