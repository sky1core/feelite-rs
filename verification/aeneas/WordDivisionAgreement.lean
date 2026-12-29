import WordDivisionModel

namespace Feelite.WordDivisionModel

open Aeneas Aeneas.Std

theorem word_at (ws : List U64) (i : ℕ) (hi : i < ws.length) :
    ws[i].val = wordsValue ws / radix ^ i % radix := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    have ha : a.val < radix := U64.lt_succ_max a
    have pos : 0 < radix := by decide
    change (a :: rest)[i].val = (a.val + radix * wordsValue rest) / radix ^ i % radix
    cases i with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      rfl
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt ha, Nat.zero_add]
      exact ih i (by simpa using hi)

theorem exact_words {n : ℕ} {q : List U64} {d r : U64}
    (value : n = wordsValue q * d.val + r.val) (bound : r.val < d.val) :
    r.val = n % d.val ∧ ∀ i (hi : i < q.length), q[i].val = n / d.val / radix ^ i % radix := by
  obtain ⟨hq, hr⟩ := (Nat.div_mod_unique (Nat.zero_lt_of_lt bound)).mpr
    ⟨show r.val + d.val * wordsValue q = n by
      rw [Nat.add_comm, Nat.mul_comm d.val, value], bound⟩
  refine ⟨hr.symm, ?_⟩
  intro i hi
  rw [hq]
  exact word_at _ i hi

theorem quotient_unique {n : ℕ} {q p : List U64} {d r t : U64}
    (len : q.length = p.length)
    (v : n = wordsValue q * d.val + r.val) (b : r.val < d.val)
    (u : n = wordsValue p * d.val + t.val) (a : t.val < d.val) :
    r = t ∧ q = p := by
  obtain ⟨rem, words⟩ := exact_words v b
  obtain ⟨rst, digits⟩ := exact_words u a
  refine ⟨(UScalar.eq_equiv _ _).mpr (rem.trans rst.symm), List.ext_getElem len ?_⟩
  intro i j k
  exact (UScalar.eq_equiv _ _).mpr ((words i j).trans (digits i k).symm)

theorem model_result {w q : Slice U64} {d r : U64}
    (len : q.val.length = w.val.length)
    (v : wordsValue w.val = wordsValue q.val * d.val + r.val) (b : r.val < d.val) :
    divWordModel w d = .ok (r, q) := by
  obtain ⟨t, p, run, size, u, a⟩ := model_euclidean w d (Nat.zero_lt_of_lt b)
  obtain ⟨er, eq⟩ := quotient_unique (size.trans len.symm) u a v b
  rw [run, er, Slice.ext _ _ eq]

theorem same_output {f g : DivWordFn} (hf : Euclidean f) (hg : Euclidean g)
    (w : Slice U64) (d : U64) (hd : 0 < d.val) : f w d = g w d := by
  obtain ⟨r, q, run, len, v, b⟩ := hf w d hd
  obtain ⟨t, p, call, size, u, a⟩ := hg w d hd
  exact (run.trans (model_result len v b).symm).trans ((model_result size u a).trans call.symm)

theorem correspondence_iff {f : DivWordFn} : Corresponds f ↔ Euclidean f := by
  refine ⟨euclidean_of_correspondence, ?_⟩
  intro h w d r q hd run
  exact (same_output h model_euclidean w d hd).trans run

theorem prefix_agrees {w q out written : Slice U64} {d r t : U64}
    (len : q.val.length = w.val.length)
    (v : wordsValue w.val = wordsValue q.val * d.val + r.val) (b : r.val < d.val)
    (size : w.val.length ≤ out.val.length) (output : written.val.length = out.val.length)
    (u : wordsValue w.val = wordsValue (written.val.take w.val.length) * d.val + t.val)
    (a : t.val < d.val) :
    t = r ∧ written.val.take w.val.length = q.val := by
  apply quotient_unique _ u a v b
  rw [List.length_take, output, Nat.min_eq_left size, len]

theorem complete_output {w q out written : Slice U64} {d r t : U64}
    (len : q.val.length = w.val.length)
    (v : wordsValue w.val = wordsValue q.val * d.val + r.val) (b : r.val < d.val)
    (size : w.val.length ≤ out.val.length) (output : written.val.length = out.val.length)
    (u : wordsValue w.val = wordsValue (written.val.take w.val.length) * d.val + t.val)
    (a : t.val < d.val)
    (tail : written.val.drop w.val.length = out.val.drop w.val.length) :
    t = r ∧ written.val = q.val ++ out.val.drop w.val.length := by
  obtain ⟨same, first⟩ := prefix_agrees len v b size output u a
  exact ⟨same, by rw [← first, ← tail, List.take_append_drop]⟩

end Feelite.WordDivisionModel

#print axioms Feelite.WordDivisionModel.word_at
#print axioms Feelite.WordDivisionModel.exact_words
#print axioms Feelite.WordDivisionModel.quotient_unique
#print axioms Feelite.WordDivisionModel.model_result
#print axioms Feelite.WordDivisionModel.same_output
#print axioms Feelite.WordDivisionModel.correspondence_iff
#print axioms Feelite.WordDivisionModel.prefix_agrees
#print axioms Feelite.WordDivisionModel.complete_output
