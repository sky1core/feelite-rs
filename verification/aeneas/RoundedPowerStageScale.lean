import RoundedPowerExtractedSpec
import SumDecimalAlignmentPremises

namespace Feelite.RoundedPowerStageScale

open Aeneas Aeneas.Std Result ControlFlow
open DivisionCorePremises (wordsValue radix)
open DivisionProof (checked words_cons words_append words_nil)
open PowerStage.feelite_decnum
open Feelite.RoundedPowerExtracted (limbs)

abbrev Mul : Type := U64 → U64 → U64 → U64 → Result (U64 × U64)
abbrev First : Type := Slice U64 → Result (Option U64 × (Option U64 → Slice U64))

structure ScaleContractsFor (mulFn : Mul) (firstFn : First) : Prop where
  mul : ∀ a b c, ∃ low high, mulFn a b c 0#u64 = .ok (low, high) ∧
    low.val + high.val * radix = a.val * b.val + c.val
  first : ∀ (s : Slice U64) (x : U64) (xs : List U64), s.val = x :: xs →
    ∃ put, firstFn s = .ok (some x, put) ∧ ∀ y : U64, (put (some y)).val = y :: xs

abbrev ScaleContracts : Prop :=
  ScaleContractsFor PowerStage.feelite_decnum.core.num.U64.carrying_mul_add
    PowerStage.feelite_decnum.core.slice.Slice.first_mut

theorem scale_contracts_satisfiable : ∃ mul first, ScaleContractsFor mul first := by
  obtain ⟨d, hd⟩ := SumDecimalAlignment.satisfiable
  exact ⟨d.mul, d.first, hd.mul, hd.first⟩

private abbrev Iter := core.slice.iter.IterMut U64
private abbrev WalkState := Iter × (Iter → Iter) × U64

private def prefixValue (xs : List U64) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixValue xs n + xs[n]!.val * radix ^ n

private theorem prefixValue_eq (xs : List U64) (n : Nat) (h : n ≤ xs.length) :
    prefixValue xs n = wordsValue (xs.take n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n < xs.length := by omega
    rw [prefixValue, ih (by omega), List.take_succ_eq_append_getElem hn, words_append]
    simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hn), getElem!_pos, hn, Nat.mul_comm]

private theorem carry_step {p q k a b l h f c x : Nat}
    (hp : p + c * k = q * f + x)
    (hl : l + h * b = a * f + c) :
    (p + l * k) + h * (k * b) = (q + a * k) * f + x := by
  calc
    _ = p + (l + h * b) * k := by ring
    _ = p + (a * f + c) * k := by rw [hl]
    _ = (p + c * k) + (a * k) * f := by ring
    _ = _ := by rw [hp]; ring

private theorem walk_correct {β : Type}
    (orig : Slice U64) (initial : U64) (factor : Nat) (allowed : U64 → Prop)
    (valid : allowed initial)
    (step : U64 → U64 → Result (U64 × U64))
    (stepCorrect : ∀ word carry, allowed carry →
      step word carry ⦃ low high => allowed high ∧
        low.val + high.val * radix = word.val * factor + carry.val ⦄)
    (finish : U64 → Iter → (Iter → Iter) → β)
    (post : β → Prop)
    (finishCorrect : ∀ carry it back, allowed carry →
      (back it).slice.length = orig.length →
      wordsValue (back it).slice.val + carry.val * radix ^ orig.length =
        wordsValue orig.val * factor + initial.val →
      post (finish carry it back)) :
    loop (fun (it, back, carry) => do
      let (o, next, update) ← core.slice.iter.IteratorIterMut.next it
      match o with
      | none => .ok (.done (finish carry next (fun tail => back (update tail none))))
      | some word =>
        let (low, high) ← step word carry
        .ok (.cont (next, fun tail => back (update tail (some low)), high)))
      ((⟨orig, 0⟩, id, initial) : WalkState) ⦃ post ⦄ := by
  let inv (s : WalkState) : Prop :=
    let (it, back, carry) := s
    it.slice = orig ∧ it.i ≤ orig.length ∧ allowed carry ∧
    ∀ tail : Iter, tail.slice.length = orig.length →
      (back tail).slice.length = orig.length ∧
      prefixValue (back tail).slice.val it.i + carry.val * radix ^ it.i =
        prefixValue orig.val it.i * factor + initial.val ∧
      ∀ j, it.i ≤ j → j < orig.length →
        (back tail).slice.val[j]! = tail.slice.val[j]!
  apply loop.spec_decr_nat (fun s : WalkState => orig.length - s.1.i) inv post
  · rintro ⟨it, back, carry⟩ ⟨hsl, hle, hc, hb⟩
    apply WP.spec_bind (core.slice.iter.IteratorIterMut.next.spec it)
    rintro ⟨o, it1, update⟩ ⟨hs, hn, ho⟩
    cases o with
    | none =>
      have iend : it.i = orig.length := by rw [hsl] at ho; omega
      obtain ⟨hlen, hval, _⟩ := hb it1 (congrArg Slice.length (hs.trans hsl))
      change (.ok (.done (finish carry it1 (fun tail => back (update tail none)))) :
        Result (ControlFlow WalkState β)) ⦃ _ ⦄
      simp only [WP.spec_ok, hn]
      apply finishCorrect _ _ _ hc hlen
      have h₁ : it.i ≤ (back it1).slice.val.length := by simpa only [hlen] using hle
      rw [prefixValue_eq _ _ h₁, prefixValue_eq _ _ hle, iend] at hval
      have heq : (back it1).slice.val.length = orig.val.length := hlen
      have hTake : List.take orig.length (back it1).slice.val = (back it1).slice.val := by
        change List.take orig.val.length _ = _
        rw [← heq, List.take_length]
      rw [hTake, show orig.length = orig.val.length from rfl, List.take_length] at hval
      exact hval
    | some word =>
      obtain ⟨hlt, hw, hi, hback⟩ := ho
      apply WP.spec_bind (stepCorrect word carry hc)
      rintro ⟨low, high⟩ ⟨validHigh, harith⟩
      have hlt' : it.i < orig.length := by simpa only [hsl] using hlt
      change (.ok (.cont (it1, (fun tail => back (update tail (some low))), high)) :
        Result (ControlFlow WalkState β)) ⦃ _ ⦄
      simp only [WP.spec_ok, hback, inv]
      refine ⟨⟨hs.trans hsl, by omega, validHigh, ?_⟩, by omega⟩
      intro tail htail
      let upd : Iter := { tail with slice := tail.slice.setAtNat it.i low }
      have hupd : upd.slice.length = orig.length := by simp [upd, htail]
      obtain ⟨hlen, hp, hsame⟩ := hb upd hupd
      refine ⟨hlen, ?_, ?_⟩
      · have hslot : (back upd).slice.val[it.i]! = low := by
          rw [hsame _ (Nat.le_refl _) hlt']
          have hset := Slice.getElem!_Nat_setAtNat tail.slice it.i it.i low
            (by simpa only [htail] using hlt')
          simpa [upd] using hset
        rw [hi, prefixValue, prefixValue, hslot, pow_succ]
        rw [hsl] at hw
        rw [← hw]
        exact carry_step hp harith
      · intro j hj hjl
        rw [hsame j (by omega) hjl]
        have hne : j ≠ it.i := by omega
        have hset := Slice.getElem!_Nat_setAtNat tail.slice it.i j low
          (by simpa only [htail] using hlt')
        simpa [upd, hne] using hset
  · refine ⟨rfl, Nat.zero_le _, valid, ?_⟩
    intro tail htail
    exact ⟨htail, by simp [prefixValue], fun _ _ _ => rfl⟩

theorem multiply_add_correct
    (mul : ∀ a b c : U64, ∃ low high,
      PowerStage.feelite_decnum.core.num.U64.carrying_mul_add a b c 0#u64 = .ok (low, high) ∧
      low.val + high.val * radix = a.val * b.val + c.val)
    (s : Slice U64) (factor init : U64) :
    ∃ carry out, radix_carry.multiply_add s factor init = .ok (carry, out) ∧
      out.val.length = s.val.length ∧
      wordsValue out.val + carry.val * radix ^ s.val.length =
        wordsValue s.val * factor.val + init.val := by
  unfold radix_carry.multiply_add
  simp only [core.slice.Slice.iter_mut, Std.bind_ok]
  have w := walk_correct s init factor.val (fun _ => True) trivial
    (fun word carry => PowerStage.feelite_decnum.core.num.U64.carrying_mul_add word factor carry 0#u64)
    (fun word carry _ => by
      obtain ⟨lo, hi, h, hv⟩ := mul word factor carry
      rw [h, WP.spec_ok]
      exact ⟨trivial, hv⟩)
    (fun carry it back => (carry, back it))
    (fun (carry, it) => it.slice.val.length = s.val.length ∧
      wordsValue it.slice.val + carry.val * radix ^ s.val.length =
        wordsValue s.val * factor.val + init.val)
    (fun _ _ _ _ hl hv => ⟨hl, hv⟩)
  obtain ⟨⟨carry, it⟩, hr, hl, hv⟩ := checked w
  change (radix_carry.multiply_add_loop ⟨s, 0⟩ id factor init) = .ok (carry, it) at hr
  change ∃ carry out, Std.bind (radix_carry.multiply_add_loop ⟨s, 0⟩ id factor init)
    (fun z => .ok (z.1, z.2.slice)) = .ok (carry, out) ∧ _
  rw [hr, Std.bind_ok]
  exact ⟨carry, it.slice, rfl, hl, hv⟩

private theorem chunk_value (d : U64) :
    (UScalar.cast .U32 (core.cmp.impls.OrdU64.min d
      (core.convert.num.FromU64U32.from decimal_limb.POWER10_CHUNK_DIGITS))).val =
      min d.val 19 := by
  let k := core.cmp.impls.OrdU64.min d
    (core.convert.num.FromU64U32.from decimal_limb.POWER10_CHUNK_DIGITS)
  have hk : k.val = min d.val 19 := by
    unfold k
    rw [core.cmp.impls.OrdU64.min_val, decimal_limb.POWER10_CHUNK_DIGITS,
      core.convert.num.FromU64U32.from_val_eq]
    rfl
  change (UScalar.cast .U32 k).val = _
  rw [UScalar.cast_val_eq, hk, Nat.mod_eq_of_lt]
  change min d.val 19 < 4294967296
  omega

private theorem small_power10_correct (k : U32) (hk : k.val ≤ 19) :
    ∃ factor, decimal_limb.small_power10 k = .ok factor ∧ factor.val = 10 ^ k.val := by
  obtain ⟨index, hcast, hval⟩ := DivisionProof.checked
    (UScalar.cast_inBounds_spec .Usize k (by scalar_tac))
  change index.val = k.val at hval
  simp only [decimal_limb.small_power10, decimal_limb.WORD_POWERS10, hcast, Std.bind_ok, Array.index_usize,
    Array.getElem?_Usize_eq, Array.make_val, hval]
  interval_cases hp : k.val <;> simp

private theorem scaleStep (c : ScaleContracts)
    (s : Slice U64) (u : Usize) (d : U64) (room : u.val ≤ s.val.length)
    (pos : 0 < d.val) (zeroTail : wordsValue (s.val.drop u.val) = 0)
    (stepFits : wordsValue s.val * 10 ^ min d.val 19 < radix ^ s.val.length) :
    ∃ (t : Slice U64) (v : Usize) (r : U64),
      decimal_limb.scale_words_loop.body s u d = .ok (ControlFlow.cont (t, v, r)) ∧
      t.val.length = s.val.length ∧ v.val ≤ t.val.length ∧ r.val = d.val - min d.val 19 ∧
      wordsValue (t.val.drop v.val) = 0 ∧ wordsValue t.val = wordsValue s.val * 10 ^ min d.val 19 := by
  have hd : d ≠ 0#u64 := fun e => by rw [e] at pos; exact Nat.lt_irrefl 0 pos
  let k := UScalar.cast .U32 (core.cmp.impls.OrdU64.min d
    (core.convert.num.FromU64U32.from decimal_limb.POWER10_CHUNK_DIGITS))
  have hk : k.val = min d.val 19 := chunk_value d
  have bound : u ≤ s.length := room
  obtain ⟨⟨⟨pre, tail⟩, back⟩, splitRun, preLen, tailLen, preVal, tailVal, backVal⟩ :=
    checked (core.slice.Slice.split_at_mut.spec s u bound)
  change pre.val.length = u.val at preLen
  change tail.val.length = s.val.length - u.val at tailLen
  change pre.val = s.val.take u.val at preVal
  change tail.val = s.val.drop u.val at tailVal
  have tailZero : wordsValue tail.val = 0 := by simpa only [tailVal] using zeroTail
  have preWhole : wordsValue pre.val = wordsValue s.val := by
    have h := congrArg wordsValue (List.take_append_drop u.val s.val)
    rw [← preVal, ← tailVal, words_append, tailZero, Nat.mul_zero, Nat.add_zero] at h
    exact h
  obtain ⟨factor, factorRun, factorVal⟩ :=
    small_power10_correct k (hk.trans_le (Nat.min_le_right _ _))
  obtain ⟨carry, out, mulRun, outLen, prod⟩ :=
    multiply_add_correct c.mul pre factor 0#u64
  have len : out.val.length = u.val := outLen.trans preLen
  rw [preLen, preWhole, factorVal, hk, show (0#u64).val = 0 from rfl, Nat.add_zero] at prod
  let kw := core.convert.num.FromU64U32.from k
  have kwVal : kw.val = min d.val 19 := (core.convert.num.FromU64U32.from_val_eq k).trans hk
  obtain ⟨r, rRun, rVal, _⟩ := checked
    (U64.sub_spec (x := d) (y := kw) (kwVal.trans_le (Nat.min_le_left _ _)))
  have rem : r.val = d.val - min d.val 19 := rVal.trans (congrArg (d.val - ·) kwVal)
  dsimp only [k] at factorRun
  dsimp only [kw, k] at rRun
  simp only [decimal_limb.scale_words_loop.body, bne_iff_ne, ite_eq_left hd, Std.lift,
    Std.bind_ok, splitRun, factorRun]
  dsimp! only
  rw [mulRun, Std.bind_ok]
  dsimp! only
  by_cases hc : carry = 0#u64
  · obtain ⟨joined, length⟩ := backVal out tail len tailLen
    refine ⟨back (out, tail), u, r, by simp only [ite_eq_right (not_not_intro hc), rRun, Std.bind_ok],
      length, by change u.val ≤ (back (out, tail)).length; rw [length]; exact room, rem, ?_, ?_⟩
    · rw [joined, ← len, List.drop_append_length, tailZero]
    · rw [joined, words_append, tailZero, Nat.mul_zero, Nat.add_zero]
      simpa only [hc, show (0#u64).val = 0 from rfl, Nat.zero_mul, Nat.add_zero] using prod
  · have hcarry : 0 < carry.val :=
      Nat.pos_of_ne_zero (fun e => hc ((UScalar.eq_equiv ..).mpr e))
    have gap : u.val < s.val.length := by
      by_contra h
      rw [show u.val = s.val.length by omega] at prod
      have boundCarry : radix ^ s.val.length ≤ carry.val * radix ^ s.val.length := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (radix ^ s.val.length) hcarry
      omega
    have hpos : 0 < tail.val.length := by omega
    cases ht : tail.val with
    | nil => simp [ht] at hpos
    | cons old rest =>
      obtain ⟨put, firstRun, putVal⟩ := c.first tail old rest ht
      change core.slice.Slice.first_mut tail = .ok (some old, put) at firstRun
      have hb : u.val + 1 ≤ Usize.max := (Nat.succ_le_of_lt gap).trans s.property
      obtain ⟨v, vRun, vVal⟩ := checked (Usize.add_spec (x := u) (y := 1#usize) hb)
      change v.val = u.val + 1 at vVal
      have newLen : (put (some carry)).val.length = tail.val.length := by
        simp only [putVal, ht, List.length_cons]
      obtain ⟨joined, length⟩ := backVal out (put (some carry)) len (newLen.trans tailLen)
      have restZero : wordsValue rest = 0 := by
        have hz := tailZero
        rw [ht, words_cons, Nat.add_eq_zero_iff, Nat.mul_eq_zero] at hz
        exact hz.2.resolve_left (by decide +kernel)
      refine ⟨back (out, put (some carry)), v, r, ?_, length, by change v.val ≤ (back (out, put (some carry))).length; rw [length, vVal]; exact Nat.succ_le_of_lt gap, rem, ?_, ?_⟩
      · rw [ite_eq_left hc, firstRun, Std.bind_ok]
        dsimp! only
        simp only [vRun, rRun, Std.bind_ok]
      · rw [joined, putVal, vVal, ← len, List.drop_append, List.drop_of_length_le (by omega),
          List.nil_append, show out.val.length + 1 - out.val.length = 1 by omega]
        exact restZero
      · rw [joined, putVal, words_append, words_cons, restZero, Nat.mul_zero, Nat.add_zero, len,
          Nat.mul_comm (radix ^ u.val)]
        exact prod

theorem scale_contract (c : ScaleContracts) : ∀ (words : Slice U64) (k : U64),
    words.val = [1#u64, 0#u64, 0#u64, 0#u64] → k.val ≤ 76 →
    ∃ r out, decimal_limb.scale_words words 1#usize k = .ok (r, out) ∧
      out.val.length = 4 ∧ limbs out.val = 10 ^ k.val := by
  intro words k start places
  let target := (10 : Nat) ^ k.val
  have targetFits : target < radix ^ 4 := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) places)
    decide +kernel
  let inv (st : Slice U64 × Usize × U64) : Prop :=
    st.1.val.length = 4 ∧ st.2.1.val ≤ st.1.val.length ∧
    wordsValue (st.1.val.drop st.2.1.val) = 0 ∧
    wordsValue st.1.val * 10 ^ st.2.2.val = target
  let post (r : Usize × U64 × Slice U64) : Prop :=
    r.2.1 = 0#u64 ∧ r.2.2.val.length = 4 ∧ wordsValue r.2.2.val = target
  have loopRun : decimal_limb.scale_words_loop words 1#usize k ⦃ post ⦄ := by
    unfold decimal_limb.scale_words_loop
    apply loop.spec_decr_nat (fun st : Slice U64 × Usize × U64 => st.2.2.val) inv post
    · rintro ⟨w, u, p⟩ ⟨len, budget, zeroTail, value⟩
      dsimp only [Prod.fst, Prod.snd] at len budget zeroTail value ⊢
      by_cases hz : p = 0#u64
      · subst p
        simp only [decimal_limb.scale_words_loop.body, bne_self_eq_false, Bool.false_eq_true,
          ite_false, WP.spec_ok]
        exact ⟨rfl, len, by simpa only [show (0#u64).val = 0 from rfl, pow_zero, Nat.mul_one] using value⟩
      · have pos : 0 < p.val := Nat.pos_of_ne_zero (fun h => hz (UScalar.eq_of_val_eq h))
        have stepFits : wordsValue w.val * 10 ^ min p.val 19 < radix ^ w.val.length := by
          rw [len]
          apply lt_of_le_of_lt _ targetFits
          rw [← value]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))
        obtain ⟨t, v, r, run, tLen, vLen, rem, tZero, tValue⟩ :=
          scaleStep c w u p budget pos zeroTail stepFits
        rw [run, WP.spec_ok]
        refine ⟨⟨tLen.trans len, vLen, tZero, ?_⟩, ?_⟩
        · change wordsValue t.val * 10 ^ r.val = target
          rw [tValue, Nat.mul_assoc, ← Nat.pow_add, show min p.val 19 + r.val = p.val by omega]
          exact value
        · change r.val < p.val
          omega
    · change words.val.length = 4 ∧ 1 ≤ words.val.length ∧
        wordsValue (words.val.drop 1) = 0 ∧ wordsValue words.val * 10 ^ k.val = target
      rw [start]
      norm_num [target, wordsValue, radix]
  obtain ⟨⟨used, carry, result⟩, run, _, resultLen, resultValue⟩ := checked loopRun
  refine ⟨(used, carry), result, ?_, resultLen, ?_⟩
  · unfold decimal_limb.scale_words
    rw [run, Std.bind_ok]
    rfl
  · exact resultValue

#print axioms scale_contract
#print axioms scale_contracts_satisfiable

end Feelite.RoundedPowerStageScale

namespace Feelite.RoundedPowerStageOrder

open Aeneas Aeneas.Std Result

def ScaleMulFor (mul : U64 → U64 → U64 → U64 → Result (U64 × U64)) : Prop :=
  ∀ a b c : U64, ∃ low high, mul a b c 0#u64 = .ok (low, high) ∧
    low.val + high.val * DivisionCorePremises.radix = a.val * b.val + c.val

abbrev ScaleMul : Prop :=
  ScaleMulFor PowerStage.feelite_decnum.core.num.U64.carrying_mul_add

private def writeFirst (s : Slice U64) : Option U64 → Slice U64
  | none => s
  | some x => s.setAtNat 0 x

def FirstMutEmptyFor
    (first : Slice U64 → Result (Option U64 × (Option U64 → Slice U64))) : Prop :=
  ∀ (s : Slice U64), s.val = [] → ∃ write, first s = .ok (s.val.head?, write) ∧
    match s.val.head? with
    | none => write none = s
    | some _ => ∀ v, write (some v) = s.setAtNat 0 v

abbrev FirstMutEmpty : Prop :=
  FirstMutEmptyFor PowerStage.feelite_decnum.core.slice.Slice.first_mut

end Feelite.RoundedPowerStageOrder
