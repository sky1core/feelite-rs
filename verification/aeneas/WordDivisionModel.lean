import WordDivisionDigitExtract

namespace Feelite.WordDivisionModel
open Aeneas Aeneas.Std Result
open WordDivisionDigitExtract.div_word (divide_limb)

abbrev DivWordFn := Slice U64 → U64 → Result (U64 × Slice U64)

def radix : Nat := 2 ^ 64

def wordsValue (words : List U64) : Nat :=
  words.foldr (fun word higher => word.val + radix * higher) 0

private theorem words_cons (w : U64) (ws : List U64) :
    wordsValue (w :: ws) = w.val + radix * wordsValue ws := rfl

private theorem words_nil : wordsValue [] = 0 := rfl

private theorem checked {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

theorem pow10_positive {d : U64} {k : Nat} (h : d.val = 10 ^ k) : 0 < d.val := by
  rw [h]
  positivity

private theorem limb_correct (word rem divisor : U64) (hr : rem.val < divisor.val) :
    ∃ quo next, divide_limb word rem divisor = .ok (quo, next) ∧
      next.val < divisor.val ∧
      rem.val * radix + word.val = quo.val * divisor.val + next.val := by
  let rwid := UScalar.cast .U128 rem
  let wwid := UScalar.cast .U128 word
  let dwid := UScalar.cast .U128 divisor
  have ca (u : U64) : (UScalar.cast .U128 u).val = u.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    exact (U64.lt_succ_max u).trans (by decide)
  have huge : rem.val * radix + word.val < divisor.val * radix := by
    have hn := Nat.mul_le_mul_right radix (Nat.succ_le_of_lt hr)
    rw [Nat.succ_mul] at hn
    have hw : word.val < radix := U64.lt_succ_max word
    omega
  have wideBound : rem.val * radix + word.val ≤ U128.max := by
    have hd : divisor.val < radix := U64.lt_succ_max divisor
    have hb := Nat.mul_lt_mul_of_pos_right hd (show 0 < radix by decide)
    have he : radix * radix = U128.max + 1 := by rw [U128.max_eq]; decide
    omega
  obtain ⟨m, hm, hmv⟩ := checked (U128.mul_spec
    (x := rwid) (y := 18446744073709551616#u128) (by
      change rwid.val * radix ≤ U128.max
      rw [ca rem]
      omega))
  change m.val = rwid.val * radix at hmv
  rw [ca rem] at hmv
  obtain ⟨wide, hw, hwv⟩ := checked (U128.add_spec (x := m) (y := wwid) (by
    rw [hmv, ca word]
    exact wideBound))
  change wide.val = m.val + wwid.val at hwv
  rw [hmv, ca word] at hwv
  have dpos : 0 < dwid.val := by rw [ca divisor]; omega
  obtain ⟨quo, hq, hqv⟩ := UScalar.div_spec wide (Nat.ne_of_gt dpos)
  obtain ⟨next, hn, hnv⟩ := checked (U128.rem_spec wide (Nat.ne_of_gt dpos))
  have qfit : quo.val < radix := by
    rw [hqv, hwv, ca divisor]
    exact (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hr)).2 (by simpa [Nat.mul_comm] using huge)
  have nfit : next.val < divisor.val := by rw [hnv, ← ca divisor]; exact Nat.mod_lt _ dpos
  have cq := UScalar.cast_val_mod_pow_of_inBounds_eq .U64 quo qfit
  have cn := UScalar.cast_val_mod_pow_of_inBounds_eq .U64 next
    (nfit.trans (U64.lt_succ_max divisor))
  refine ⟨UScalar.cast .U64 quo, UScalar.cast .U64 next, ?_, ?_, ?_⟩
  · unfold divide_limb
    change (rwid * 18446744073709551616#u128 : Result U128) = .ok m at hm
    change (m + wwid : Result U128) = .ok wide at hw
    change (wide / dwid : Result U128) = .ok quo at hq
    change (wide % dwid : Result U128) = .ok next at hn
    simp only [Std.lift, Std.bind_ok,
      show UScalar.cast .U128 rem = rwid from rfl,
      show UScalar.cast .U128 word = wwid from rfl, show UScalar.cast .U128 divisor = dwid from rfl,
      hm, hw, hq, hn]
  · rw [cn]; exact nfit
  · rw [cq, cn, hqv, hnv, ← hwv]
    change wide.val = wide.val / dwid.val * dwid.val + wide.val % dwid.val
    simpa only [Nat.mul_comm] using (Nat.div_add_mod wide.val dwid.val).symm

/-- The hand-written part models the mutable map in Rust `div_word_in_place` and the
reversed traversal in `divide_words`. The monadic recursive call processes every higher limb
first. Rebuilding the quotient at the head writes it to the original slot. The digit call
(`divide_limb`) is extracted. -/
def divideWords : List U64 → U64 → Result (U64 × List U64)
  | [], _ => .ok (0#u64, [])
  | word :: words, d => do
    let (incoming, higher) ← divideWords words d
    let (quo, remainder) ← divide_limb word incoming d
    .ok (remainder, quo :: higher)

private theorem divideWords_correct (input : List U64) (d : U64) (hd : 0 < d.val) :
    ∃ r out, divideWords input d = .ok (r, out) ∧ out.length = input.length ∧
      wordsValue input = wordsValue out * d.val + r.val ∧ r.val < d.val := by
  induction input with
  | nil =>
    exact ⟨0#u64, [], rfl, rfl, by simp [words_nil], hd⟩
  | cons w ws ih =>
    obtain ⟨incoming, higher, recur, len, eq, hl⟩ := ih
    obtain ⟨quo, rem, step, below, arith⟩ := limb_correct w incoming d hl
    refine ⟨rem, quo :: higher, ?_, by simp [len], ?_, below⟩
    · simp only [divideWords, recur, Std.bind_ok]
      change Std.bind (divide_limb w incoming d) (fun z => .ok (z.2, z.1 :: higher)) = _
      simp only [step, Std.bind_ok]
    · rw [words_cons, words_cons, eq]
      calc
        _ = ((quo.val * d.val + rem.val) + radix * (wordsValue higher * d.val)) := by
          rw [← arith]
          ring
        _ = _ := by ring

def divWordModel (input : Slice U64) (d : U64) : Result (U64 × Slice U64) := do
  let (r, out) ← divideWords input.val d
  if h : out.length ≤ Usize.max then .ok (r, Slice.from out h) else .fail .panic

def Euclidean (f : DivWordFn) : Prop :=
  ∀ (words : Slice U64) (d : U64), 0 < d.val →
    ∃ r q, f words d = .ok (r, q) ∧ q.val.length = words.val.length ∧
      wordsValue words.val = wordsValue q.val * d.val + r.val ∧ r.val < d.val

theorem model_euclidean : Euclidean divWordModel := by
  intro input d hd
  obtain ⟨r, out, run, len, eq, rem⟩ := divideWords_correct input.val d hd
  have h : out.length ≤ Usize.max := len.trans_le input.property
  exact ⟨r, Slice.from out h, by
    simp only [divWordModel, run, Std.bind_ok]
    change (if h : out.length ≤ Usize.max then Result.ok (r, Slice.from out h) else Result.fail .panic) = _
    rw [dite_eq_left h],
    by simpa only [Slice.from_val] using len, by simpa only [Slice.from_val] using eq, rem⟩

/-- Unresolved correspondence premise between the hand-written traversal and a product
extraction's in-place operation, on its positive-divisor domain. -/
def Corresponds (f : DivWordFn) : Prop :=
  ∀ (words : Slice U64) (d : U64) (r : U64) (q : Slice U64), 0 < d.val →
    divWordModel words d = .ok (r, q) → f words d = .ok (r, q)

theorem euclidean_of_correspondence {f : DivWordFn} (h : Corresponds f) : Euclidean f := by
  intro input d hd
  obtain ⟨r, q, run, len, eq, rem⟩ := model_euclidean input d hd
  exact ⟨r, q, h input d r q hd run, len, eq, rem⟩

#print axioms limb_correct
#print axioms model_euclidean
#print axioms euclidean_of_correspondence

end Feelite.WordDivisionModel
