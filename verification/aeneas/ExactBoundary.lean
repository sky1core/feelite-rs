import LinkedArithmetic
import CoreWorld.ExactArithmeticActiveMultiply
import CoreWorld.ExactDecimalArithmeticCanonical

namespace Feelite.ExactBoundary

open RestatementView (Run ValidSlots WideReads IsNarrow stored SelectsNarrow StoreValue toFixed)
open feelite.number (WideSlots)

open Aeneas Aeneas.Std
open BoundarySpec
open LinkedArithmetic (Primitives kernel)
open feelite.Feelite
open DecimalStorage
open ArithmeticPrecision (Excess)



open private storage_return from DecimalQuantize

theorem storage :
  Primitives → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ slots op a b span label,
    let q := combined op (value (stored a)) (value (stored b))
    let run := LinkedArithmetic.stored slots span label op a b
    Storable q → BoundaryFinalStatementTypes.OperandSearch →
    ∃ x, feelite.Feelite.ExactDecimalArithmeticSpec.withOperands kernel op (stored a).1 (stored b).1 = .ok (.Ok x) ∧
      PublicClassificationSpec.valueOf (toFixed x) = q ∧ Canonical (toFixed x) ∧
      ((IsNarrow a ∧ IsNarrow b ∨ WideReads) → run = feelite.eval.numeric.store_exact slots span label x) ∧
      (Fits 76 q → (IsNarrow a ∧ IsNarrow b ∨ WideReads) → ValidSlots slots → (¬ SelectsNarrow (toFixed x) → StoreValue) →
        Run (NumberStorageSpec.StorageReturnsAt slots x) run (fun (out, next) =>
          ∃ n, out = .Ok n ∧ (stored n).1 = toFixed x ∧ Holds (stored n) q ∧ ValidSlots next ∧
            ((stored n).2 = .Ok () ↔ Fits 38 q))) ∧
      (¬ Fits 76 q → (IsNarrow a ∧ IsNarrow b ∨ WideReads) → run = (do let out ← failed (feelite.eval.numeric.range_overflow span label); pure (out, slots))) := by
  intro p library slots op a b span label q run physical search
  obtain ⟨r, raw, correct⟩ := LinkedArithmetic.canonical p search op (stored a).1 (stored b).1
  rw [BoundaryArithmeticProof.combined_eq] at correct
  cases r with
  | Err e =>
    cases e
    exact False.elim (correct.1 ((BoundaryArithmeticProof.storable_iff _).mpr physical))
  | Ok x =>
    let f := toFixed x
    have eq : PublicClassificationSpec.valueOf f = q := (BoundaryArithmeticProof.value_eq _).symm.trans correct.1
    have sameStorage : RestatementView.value f = q :=
      (BoundaryFinalStatementTypes.storage_value_eq f).trans eq
    have canon := BoundaryArithmeticProof.canonical_of f correct.2
    have call (reads : IsNarrow a ∧ IsNarrow b ∨ WideReads) :
        run = feelite.eval.numeric.store_exact slots span label x := by
      have lhs := BoundaryFinalStatementTypes.operand_of_search search a
        (fun wide => reads.resolve_left (fun narrow => wide narrow.1))
      have rhs := BoundaryFinalStatementTypes.operand_of_search search b
        (fun wide => reads.resolve_left (fun narrow => wide narrow.2))
      have r : LinkedArithmetic.linkedKernel op a b = .ok (.Ok x) := by
        unfold LinkedArithmetic.linkedKernel
        rw [lhs, rhs]
        exact raw
      unfold run LinkedArithmetic.stored
      rw [r, Std.bind_ok]
    refine ⟨x, raw, eq, canon, call, ?_, ?_⟩
    · intro fit reads valid content
      have fitF : Fits 76 (RestatementView.value f) := sameStorage.symm ▸ fit
      let c := library.1 f
      have observed := (BoundaryCommon.store_exact library.2 slots span label x c).1 fitF valid content
      rw [call reads]
      refine ⟨?_, ?_⟩
      · intro pair computed
        obtain ⟨n, resultEq, classification, encoded, outValid, _, classified⟩ := observed.1 _ computed
        change n = RestatementView.encode (f, classification) at encoded
        have fields : stored n = (f, classification) := by
          rw [encoded, NumberStorageProof.encoded_fields (c.exponent fitF)]
        have holds : Holds (stored n) q := by rw [fields]; exact ⟨eq, classified⟩
        exact ⟨n, resultEq, congrArg Prod.fst fields, holds, outValid, by
          rw [DecimalArithmetic.classification n holds.2, holds.1]⟩
      · intro returns
        exact observed.2 (storage_return slots x
          ⟨c.classification, fun _ => c.exponent fitF, c.branch, c.fromResidual⟩ fitF returns)
    · intro outside reads
      exact (LinkedArithmetic.holds p search library slots span label op a b reads).2 outside

theorem limits :
  ∀ (m : ℤ) (s : ℕ) (_last : ¬ (10 : ℤ) ∣ m) (_scale : s ≤ 76),
    let q := (m : ℚ) * 10 ^ (-(s : ℤ))
    (Fits 76 q ↔ m.natAbs < 10 ^ 76) ∧ (Storable q ↔ m.natAbs < 2 ^ 256) := by
  intro m s last scale q
  refine ⟨⟨fun h => ((normalized last 76).mp h).1, fun small =>
    ⟨m, s, small, scale, rfl⟩⟩, ?_, fun small => ⟨m, -(s : ℤ), small, by omega, by omega, rfl⟩⟩
  rintro ⟨c, t, small, _, _, eq⟩
  have le : t ≤ -(s : ℤ) := by
    by_contra! h
    exact h.ne (PublicClassificationSpecIndependent.normalForm_unique_le h.le last eq.symm).2
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr le)
  have shift : -(s : ℤ) = t + k := by omega
  have coeff : c = m * 10 ^ k := by
    have rational : (c : ℚ) = (m : ℚ) * 10 ^ k := by
      apply mul_right_cancel₀ (PublicClassificationSpecIndependent.ten_zpow_ne t)
      rw [eq, show q = (m : ℚ) * 10 ^ (-(s : ℤ)) from rfl, shift,
        zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast]
      ring
    exact_mod_cast rational
  rw [coeff, Int.natAbs_mul, Int.natAbs_pow] at small
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) small

theorem adjacent :
  ∀ (s : ℕ) (_pos : 1 ≤ s) (_scale : s ≤ 76)
    (d : ℤ) (_digit : 1 ≤ d) (_single : d ≤ 9),
    let x := (10 : ℚ)^75
    let y := (d : ℚ) * 10 ^ (-(s : ℤ))
    Fits 76 x ∧ Fits 76 y ∧ (Fits 76 (x-y) ↔ s = 1) ∧ ¬ Fits 76 (x+y) ∧
    (Storable (x-y) ↔ s ≤ 2) ∧ (Storable (x+y) ↔ s ≤ 2) := by
  intro s pos scale d digit single x y
  let z := (10 : ℤ)^(75+s)
  have div : (10 : ℤ) ∣ z := dvd_pow_self _ (by omega)
  have move : (z : ℚ) * 10 ^ (-(s : ℤ)) = x := by
    dsimp only [z, x]
    rw [Int.cast_pow, Int.cast_ofNat, pow_add, mul_assoc, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (by positivity), mul_one]
  have sub : x-y = ((z-d : ℤ) : ℚ) * 10 ^ (-(s : ℤ)) := by
    rw [Int.cast_sub, sub_mul, move]
  have add : x+y = ((z+d : ℤ) : ℚ) * 10 ^ (-(s : ℤ)) := by
    rw [Int.cast_add, add_mul, move]
  have lower : (10 : ℤ)^76 ≤ z := pow_le_pow_right₀ (by decide) (by omega)
  have less : ¬ (10 : ℤ) ∣ (z-d) := by omega
  have more : ¬ (10 : ℤ) ∣ (z+d) := by omega
  rw [sub, add, (limits _ _ less scale).1, (limits _ _ more scale).1,
    (limits _ _ less scale).2, (limits _ _ more scale).2]
  refine ⟨⟨10^75, 0, by decide, by decide, by norm_num [x]⟩, ⟨d,s,by omega,scale,rfl⟩, ?_⟩
  by_cases one : s = 1
  · subst s
    dsimp [z]
    omega
  have high : (10 : ℤ)^77 ≤ z := pow_le_pow_right₀ (by decide) (by omega)
  by_cases two : s ≤ 2
  · have top : z ≤ (10 : ℤ)^77 := pow_le_pow_right₀ (by decide) (by omega)
    omega
  have large : (10 : ℤ)^78 ≤ z := pow_le_pow_right₀ (by decide) (by omega)
  omega

theorem kernel_iff :
  Primitives → BoundaryFinalStatementTypes.OperandSearch →
  ∀ (op : Operation) (a b : Number),
    let q := combined op (value (stored a)) (value (stored b))
    let run := feelite.Feelite.ExactDecimalArithmeticSpec.withOperands kernel op (stored a).1 (stored b).1
    ((∃ x, run = .ok (.Ok x) ∧ PublicClassificationSpec.valueOf (toFixed x) = q ∧ Canonical (toFixed x)) ↔ Storable q) ∧
    (run = .ok (.Err .Unrepresentable) ↔ ¬ Storable q) := by
  intro p search op a b
  dsimp only
  obtain ⟨r, run, correct⟩ := LinkedArithmetic.canonical p search op (stored a).1 (stored b).1
  rw [BoundaryArithmeticProof.combined_eq] at correct
  rw [run]
  cases r with
  | Err e =>
    cases e
    have bad : ¬ Storable (combined op (value (stored a)) (value (stored b))) :=
      fun h => correct.1 ((BoundaryArithmeticProof.storable_iff _).mpr h)
    simp [bad, Result.ok.injEq]
  | Ok x =>
    have eq : PublicClassificationSpec.valueOf (toFixed x) = combined op (value (stored a)) (value (stored b)) :=
      (BoundaryArithmeticProof.value_eq _).symm.trans correct.1
    have fit := BoundaryCommon.storable_stored (toFixed x)
    rw [eq] at fit
    simp [fit, eq, BoundaryArithmeticProof.canonical_of _ correct.2, Result.ok.injEq]
theorem pair :
  Primitives → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ s : ℕ, 1 ≤ s → s ≤ 76 → ∀ d : ℤ, 1 ≤ d → d ≤ 9 →
    let x := (10 : ℚ)^75
    let y := (d : ℚ) * 10 ^ (-(s : ℤ))
    ∃ a b : Number, Holds (stored a) x ∧ Holds (stored b) y ∧ IsNarrow a ∧ IsNarrow b ∧
      ∀ op : Operation, op ≠ .Multiply → BoundaryFinalStatementTypes.OperandSearch →
        let q := combined op x y
        let k := feelite.Feelite.ExactDecimalArithmeticSpec.withOperands kernel op (stored a).1 (stored b).1
        ((∃ u, k = .ok (.Ok u) ∧ PublicClassificationSpec.valueOf (toFixed u) = q ∧ Canonical (toFixed u)) ↔ s ≤ 2) ∧
        (k = .ok (.Err .Unrepresentable) ↔ 3 ≤ s) ∧
        ∀ slots span label,
          let run := LinkedArithmetic.stored slots span label op a b
          ((∃ n next, run = .ok (.Ok n, next) ∧ Holds (stored n) q ∧ Canonical (stored n).1) →
            op = .Subtract ∧ s = 1) ∧
          (op = .Subtract → s = 1 → ValidSlots slots →
            ∃ u, k = .ok (.Ok u) ∧ ((¬ SelectsNarrow (toFixed u) → StoreValue) →
              Run (NumberStorageSpec.StorageReturnsAt slots u) run (fun (out, next) =>
                ∃ n, out = .Ok n ∧ Holds (stored n) q ∧ Canonical (stored n).1 ∧ ValidSlots next))) ∧
          (op = .Add ∨ 2 ≤ s → run = (do let out ← failed (feelite.eval.numeric.range_overflow span label); pure (out, slots))) := by
  intro p library s pos scale d digit single x y
  obtain ⟨fx, fy, sub, add, lo, hi⟩ := adjacent s pos scale d digit single
  obtain ⟨a, ha, na⟩ := ArithmeticPrecision.narrow_at 1#u64 75 (by decide) false
  have db : d.toNat < 2 ^ UScalarTy.U64.numBits := by
    change d.toNat < 2 ^ 64
    omega
  let word : U64 := U64.ofNatCore d.toNat db
  have hd : word.val = d.toNat := rfl
  obtain ⟨b, hb, nb⟩ := ArithmeticPrecision.narrow_at word (-(s : ℤ)) (by omega) false
  have ha' : Holds (stored a) x := by simpa [x] using ha
  have hb' : Holds (stored b) y := by
    have cast : (d.toNat : ℚ) = (d : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ d by omega)
    simp only [Bool.false_eq_true, ite_false, hd, cast] at hb
    exact hb
  refine ⟨a,b,ha',hb',na,nb,?_⟩
  intro op basic search q k
  have iffK := kernel_iff p search op a b
  dsimp only at iffK
  rw [ha'.1, hb'.1] at iffK
  have phys : Storable q ↔ s ≤ 2 := by
    cases op
    · exact hi
    · exact lo
    · exact False.elim (basic rfl)
  have fits : Fits 76 q ↔ op = .Subtract ∧ s = 1 := by
    cases op
    · exact ⟨fun h => (add h).elim, fun h => by cases h.1⟩
    · exact ⟨fun h => ⟨rfl, sub.mp h⟩, fun h => sub.mpr h.2⟩
    · exact False.elim (basic rfl)
  refine ⟨iffK.1.trans phys, iffK.2.trans (not_congr phys |>.trans (by omega)), ?_⟩
  intro slots span label run
  have h := LinkedArithmetic.holds p search library slots span label op a b (.inl ⟨na,nb⟩)
  have succ := LinkedArithmetic.success_iff p search library slots span label op a b
  dsimp only at h succ
  rw [ha'.1,hb'.1] at h succ
  refine ⟨fun good => fits.mp (succ.1 good (.inl ⟨na,nb⟩)), ?_, fun bad => h.2 (fun good => ?_)⟩
  · intro subtract one valid
    have fit := fits.mpr ⟨subtract,one⟩
    have phys' := (phys.mpr (by omega))
    obtain ⟨u, hu, _, canon, _, yes, _⟩ := storage p library slots op a b span label (by rwa [ha'.1,hb'.1]) search
    refine ⟨u, hu, fun content => ?_⟩
    have f' : Fits 76 (combined op (value (stored a)) (value (stored b))) := by rwa [ha'.1,hb'.1]
    have observed := yes f' (.inl ⟨na,nb⟩) valid content
    refine ⟨?_, observed.2⟩
    intro pair computed
    obtain ⟨n, out, eq, hn, val, _⟩ := observed.1 pair computed
    rw [ha'.1,hb'.1] at hn
    exact ⟨n, out, hn, eq.symm ▸ canon, val⟩
  · obtain ⟨rfl, one⟩ := fits.mp good
    simp [one] at bad

open feelite.Feelite.ExactDecimalArithmeticCanonical.Words (wordsValue)
open feelite.feelite_decnum.fixed_exact.normalized (product_coefficient_words)

open feelite.Feelite.ExactDecimalArithmeticCanonical.Words (encodeWords encodeWords_length wordsValue_encode)

private theorem input :
  PublicClassificationPremises.Contracts →
  ∀ (c : ℕ) (_small : c < 10^76) (e : I64) (_lo : -76 ≤ e.val) (_hi : e.val ≤ 0),
    let q := (c : ℚ) * 10 ^ e.val
    ∃ n : Number, PublicClassificationSpec.coefficientValue (stored n).1.coefficient = c ∧
      (stored n).1.exponent = e ∧ (stored n).1.negative = false ∧ Holds (stored n) q ∧ Fits 76 q := by
  intro domain c small e lo hi q
  let x : PublicClassificationSpec.FixedExactDecimal :=
    ⟨Array.make 4#usize (encodeWords 4 c) (encodeWords_length 4 c), e, false⟩
  have magnitude : PublicClassificationSpec.coefficientValue x.coefficient = c :=
    wordsValue_encode 4 c (small.trans (by decide))
  obtain ⟨tag, classified, _⟩ := classifyNumber_holds domain x.coefficient x.exponent
  let n : Number := .Wide ⟨⟨x, tag⟩⟩
  have eq : (stored n).1 = x := rfl
  refine ⟨n, by rw [eq, magnitude], rfl, rfl, ⟨?_, classified⟩, ⟨c, (-e.val).toNat, by simpa using small, by omega, ?_⟩⟩
  · rw [value, eq, BoundaryCommon.valueOf_eq, magnitude]
    change ((if false = true then -(c : ℤ) else (c : ℤ)) : ℤ) * (10 : ℚ)^e.val = q
    simp [q]
  · rw [show -((-e.val).toNat : ℤ) = e.val by omega, Int.cast_natCast]

private theorem product_integer_words (search : BoundaryFinalStatementTypes.OperandSearch)
    (s : Slice U64) (bound : s.val.length ≤ 8) :
    ∃ u, feelite.feelite_decnum.payload.integer_words s = .ok u ∧
      feelite.Feelite.DecimalModuloProof.Trimmed s.val u.val := by
  open feelite.Feelite.DecimalModuloPremises in
  unfold feelite.feelite_decnum.payload.integer_words
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change ∃ u, Std.bind (feelite.Feelite.DecimalModuloPremises.extractedRPosition ⟨s, 0⟩)
    (fun (o, _) => feelite.Feelite.DecimalModuloPremises.extractedMapOr o) = .ok u ∧ _
  obtain ⟨⟨position, rest₀⟩, model⟩ := SliceSearch.nonzeroFromBack_ok s.val.length ⟨s, 0⟩
  obtain ⟨_, hr⟩ := feelite.Feelite.DivisionWordSearch.premise search ⟨s, 0⟩ rfl position rest₀ model
  have mapOr : feelite.Feelite.DecimalModuloPremises.MapOrPremise feelite.Feelite.DecimalModuloPremises.extractedMapOr :=
    ⟨rfl, fun _ _ => rfl⟩
  have used := SliceSearch.nonzeroFromBack_used feelite.Feelite.DecimalModuloPremises.extractedMapOr
    mapOr.1 mapOr.2 s bound
  rw [model, Std.bind_ok] at used
  rw [show feelite.Feelite.DecimalModuloPremises.extractedRPosition ⟨s,0⟩ = _ from hr, Std.bind_ok]
  exact used

theorem product :
  feelite.feelite_decnum.MulCarryContract → BoundaryFinalStatementTypes.OperandSearch →
  ∀ (a b : Number),
    ∃ out, product_coefficient_words (stored a).1.coefficient (stored b).1.coefficient = .ok out ∧
      wordsValue out.val = PublicClassificationSpec.coefficientValue (stored a).1.coefficient *
        PublicClassificationSpec.coefficientValue (stored b).1.coefficient := by
  intro carry search a b
  let x := (stored a).1.coefficient
  let y := (stored b).1.coefficient
  obtain ⟨al, hal, hla⟩ := product_integer_words search x.to_slice (by simp [Array.val_to_slice,x.property])
  obtain ⟨bl, hbl, hlb⟩ := product_integer_words search y.to_slice (by simp [Array.val_to_slice,y.property])
  rw [Array.val_to_slice] at hla hlb
  obtain ⟨ap, ha, hpa⟩ := feelite.Feelite.DecimalModuloProof.array_prefix x al hla.1
  obtain ⟨bp, hb, hpb⟩ := feelite.Feelite.DecimalModuloProof.array_prefix y bl hlb.1
  let out := Array.repeat 8#usize 0#u64
  have active {v : feelite.feelite_decnum.Uint256} {i : Usize} {s : Slice U64}
      (ht : feelite.Feelite.DecimalModuloProof.Trimmed v.val i.val) (hs : s.val = v.val.take i.val) :
      feelite.Feelite.ExactDecimalArithmeticPremises.ActivePrefix s := by
    rw [feelite.Feelite.ExactDecimalArithmeticPremises.ActivePrefix, hs, List.length_take, v.property]
    exact ⟨Nat.min_le_right .., ht.2.2⟩
  obtain ⟨z, hz, hlen, hv⟩ := feelite.feelite_decnum.mulActiveExactArithmetic carry ap bp out.to_slice
    (active hla hpa) (active hlb hpb) rfl
  change ∃ out, product_coefficient_words x y = .ok out ∧ _
  simp only [product_coefficient_words,
    feelite.ArrayU648.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.product,
    Array.to_slice_mut, Std.lift, Std.bind_ok, hal, hbl, ha, hb]
  change ∃ p, Std.bind (feelite.feelite_decnum.fixed_exact.normalized.mul_active ap bp out.to_slice)
    (fun s => .ok (Array.from_slice out s)) = .ok p ∧ _
  rw [hz, Std.bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [Array.from_slice_val _ _ hlen, hv, hpa, hpb]
  change feelite.Feelite.DecimalModuloPremises.wordsValue (x.val.take al.val) * feelite.Feelite.DecimalModuloPremises.wordsValue (y.val.take bl.val) = _
  rw [hla.value, hlb.value]
  rfl

theorem wide :
  Primitives → feelite.feelite_decnum.MulCarryContract → BoundaryFinalStatementTypes.OperandSearch →
  NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ slots span label,
    let m : ℕ := 10^38 - 1
    ∃ (a b : Number) (out : Array U64 8#usize) (d : feelite.Feelite.ExactDecimalArithmeticSpec.RawResult),
      Holds (stored a) ((m : ℚ) * 5^40) ∧ Holds (stored b) ((m : ℚ) * 2^40 * 10^(-40 : ℤ)) ∧
      Fits 76 (value (stored a)) ∧ Fits 76 (value (stored b)) ∧
      product_coefficient_words (stored a).1.coefficient (stored b).1.coefficient = .ok out ∧
      wordsValue out.val = m^2 * 10^40 ∧
      2^384 ≤ wordsValue out.val ∧ wordsValue out.val < 2^448 ∧
      feelite.Feelite.ExactDecimalArithmeticSpec.withOperands kernel .Multiply (stored a).1 (stored b).1 = .ok d ∧
      ∃ x, d = .Ok x ∧ PublicClassificationSpec.valueOf (toFixed x) = (m : ℚ)^2 ∧ Canonical (toFixed x) ∧
        (WideReads → ValidSlots slots → StoreValue →
          Run (NumberStorageSpec.StorageReturnsAt slots x) (LinkedArithmetic.stored slots span label .Multiply a b)
            (fun (result, next) =>
              ∃ n, result = .Ok n ∧ (stored n).1 = toFixed x ∧ Holds (stored n) ((m : ℚ)^2) ∧
                Canonical (stored n).1 ∧ (stored n).2 ≠ .Ok () ∧ ValidSlots next)) := by
  intro p carry search library slots span label m
  let zero : PublicClassificationSpec.FixedExactDecimal := ⟨Array.repeat 4#usize 0#u64, 0#i64, false⟩
  have domain := (library.1 zero).classification
  obtain ⟨a, ca, _, _, ha, fa⟩ :=
    input domain (m * 5^40) (by unfold m; decide) 0#i64 (by decide) (by decide)
  obtain ⟨b, cb, _, _, hb, fb⟩ :=
    input domain (m * 2^40) (by unfold m; decide) (-40)#i64 (by decide) (by decide)
  obtain ⟨out, op, prod⟩ := product carry search a b
  rw [ca, cb] at prod
  have big : wordsValue out.val = m^2 * 10^40 := by
    rw [prod, show (10 : ℕ) = 5 * 2 from rfl, mul_pow]
    ring
  have ha' : Holds (stored a) ((m : ℚ) * 5^40) := by
    change Holds (stored a) (((m * 5^40 : ℕ) : ℚ) * 10^(0 : ℤ)) at ha
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_zero, mul_one] using ha
  have hb' : Holds (stored b) ((m : ℚ) * 2^40 * 10^(-40 : ℤ)) := by
    change Holds (stored b) (((m * 2^40 : ℕ) : ℚ) * 10^(-40 : ℤ)) at hb
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hb
  have val : combined .Multiply (value (stored a)) (value (stored b)) = (m : ℚ)^2 := by
    rw [ha'.1, hb'.1, combined]
    norm_num
  have fit : Fits 76 ((m : ℚ)^2) := by
    refine ⟨(m : ℤ)^2, 0, ?_, by decide, by simp⟩
    unfold m
    decide
  obtain ⟨x, result, valueX, canon, _, yes, _⟩ :=
    storage p library slots .Multiply a b span label (capacity (val.symm ▸ fit)) search
  rw [val] at valueX yes
  refine ⟨a,b,out,.Ok x,ha',hb',by rw [ha.1]; exact fa,by rw [hb.1]; exact fb,op,big,?_,?_,result,x,rfl,valueX,canon,?_⟩
  · rw [big, show (384 : ℕ) = 192+192 from rfl, pow_add]
    unfold m
    decide
  · rw [big, show (448 : ℕ) = 224+224 from rfl, pow_add]
    unfold m
    decide
  · intro reads valid content
    have h := yes fit (.inr reads) valid (fun _ => content)
    refine ⟨?_, h.2⟩
    intro pair computed
    obtain ⟨n, out, eq, holds, valid', pub⟩ := h.1 pair computed
    refine ⟨n,out,eq,holds,eq.symm ▸ canon,?_ ,valid'⟩
    intro ok
    have lt := magnitude_lt (pub.mp ok)
    norm_num [m] at lt

end Feelite.ExactBoundary

#print axioms Feelite.ExactBoundary.storage
#print axioms Feelite.ExactBoundary.limits
#print axioms Feelite.ExactBoundary.adjacent
#print axioms Feelite.ExactBoundary.kernel_iff
#print axioms Feelite.ExactBoundary.pair
#print axioms Feelite.ExactBoundary.product
#print axioms Feelite.ExactBoundary.wide
