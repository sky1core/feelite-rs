import NumberContractDefinitions

namespace Feelite.ExactComparisonPremiseModels

open Aeneas Aeneas.Std
open NumberMultiply (radix)
open NumberCmp (Exhausts compareLists)

private theorem radix_pos : 0 < radix := by decide

private theorem limb_sum_lt_radix_sq (x factor incoming : U64) :
    x.val * factor.val + incoming.val < radix * radix := by
  have hx := U64.lt_succ_max x
  have hf := U64.lt_succ_max factor
  have hi := U64.lt_succ_max incoming
  change x.val < 18446744073709551616 at hx
  change factor.val < 18446744073709551616 at hf
  change incoming.val < 18446744073709551616 at hi
  have hmul : x.val * factor.val ≤ 18446744073709551615 * 18446744073709551615 :=
    Nat.mul_le_mul (by omega) (by omega)
  change x.val * factor.val + incoming.val < 18446744073709551616 * 18446744073709551616
  omega

private def intrinsicModel : IntrinsicFn := fun x factor incoming _ =>
  let n := x.val * factor.val + incoming.val
  Result.ok
    (UScalar.ofNatCore (n % radix) (Nat.mod_lt _ radix_pos),
     UScalar.ofNatCore (n / radix)
       ((Nat.div_lt_iff_lt_mul radix_pos).2 (limb_sum_lt_radix_sq x factor incoming)))

private theorem intrinsicModel_satisfies : IntrinsicPremise intrinsicModel := by
  intro x factor incoming
  refine ⟨_, _, rfl, ?_⟩
  change (x.val * factor.val + incoming.val) % radix +
      (x.val * factor.val + incoming.val) / radix * radix =
    x.val * factor.val + incoming.val
  rw [Nat.mul_comm (_ / radix) radix, Nat.mod_add_div]

universe u v

theorem exhausts_deterministic {It : Type u} {Item : Type v}
    (inst : core.iter.traits.iterator.Iterator It Item)
    (it : It) (xs ys : List Item)
    (hx : Exhausts inst it xs) (hy : Exhausts inst it ys) :
    xs = ys := by
  induction xs generalizing it ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨_, hx⟩ := hx
      obtain ⟨_, hy, _⟩ := hy
      have h := Result.ok_injective (hx.symm.trans hy)
      have hn := congrArg Prod.fst h
      cases hn
  | cons x xs ih =>
    cases ys with
    | nil =>
      obtain ⟨_, hx, _⟩ := hx
      obtain ⟨_, hy⟩ := hy
      have h := Result.ok_injective (hx.symm.trans hy)
      have hn := congrArg Prod.fst h
      cases hn
    | cons y ys =>
      obtain ⟨ix, hx, hxs⟩ := hx
      obtain ⟨iy, hy, hys⟩ := hy
      have h := Result.ok_injective (hx.symm.trans hy)
      have hhead : x = y := Option.some.inj (congrArg Prod.fst h)
      have htail : ix = iy := congrArg Prod.snd h
      subst y
      subst iy
      rw [ih ix ys hxs hys]

private def CmpOutcome {Self Input Item RightIter : Type}
    (leftInst : core.iter.traits.iterator.Iterator Self Item)
    (rightInst : core.iter.traits.collect.IntoIterator Input Item RightIter)
    (ordInst : core.cmp.Ord Item) (left : Self) (right : Input)
    (order : Ordering) : Prop :=
  ∃ (rightIter : RightIter) (xs ys : List Item),
    rightInst.into_iter right = Result.ok rightIter ∧
    Exhausts leftInst left xs ∧ Exhausts rightInst.iteratorInst rightIter ys ∧
    compareLists ordInst.cmp xs ys = Result.ok order

private theorem cmpOutcome_unique {Self Input Item RightIter : Type}
    (leftInst : core.iter.traits.iterator.Iterator Self Item)
    (rightInst : core.iter.traits.collect.IntoIterator Input Item RightIter)
    (ordInst : core.cmp.Ord Item) (left : Self) (right : Input)
    (a b : Ordering) :
    CmpOutcome leftInst rightInst ordInst left right a →
    CmpOutcome leftInst rightInst ordInst left right b → a = b := by
  rintro ⟨ra, xs, ys, hIntoA, hxa, hya, hca⟩
    ⟨rb, xs', ys', hIntoB, hxb, hyb, hcb⟩
  have hr := Result.ok_injective (hIntoA.symm.trans hIntoB)
  subst rb
  have hx := exhausts_deterministic leftInst left xs xs' hxa hxb
  have hy := exhausts_deterministic rightInst.iteratorInst ra ys ys' hya hyb
  subst xs'
  subst ys'
  exact Result.ok_injective (hca.symm.trans hcb)

private noncomputable def iteratorCmpModel : IteratorCmpFn :=
  fun leftInst rightInst ordInst left right => by
    classical
    exact if h : ∃ order, CmpOutcome leftInst rightInst ordInst left right order then
      Result.ok (Classical.choose h)
    else Result.div

private theorem iteratorCmpModel_satisfies : IteratorCmpPremise iteratorCmpModel := by
  intro _ _ _ _ leftInst rightInst ordInst left right rightIter xs ys order hi hx hy ho
  have hw : CmpOutcome leftInst rightInst ordInst left right order :=
    ⟨rightIter, xs, ys, hi, hx, hy, ho⟩
  have he : ∃ o, CmpOutcome leftInst rightInst ordInst left right o := ⟨order, hw⟩
  dsimp only [iteratorCmpModel]
  rw [dite_eq_left he]
  rw [cmpOutcome_unique leftInst rightInst ordInst left right _ _ (Classical.choose_spec he) hw]

private def referenceOrdModel : ReferenceOrdFn := fun ordInst x y => ordInst.cmp x y

private theorem referenceOrdModel_satisfies : ReferenceOrdPremise referenceOrdModel := by
  intro _ ordInst x y
  rfl

theorem intrinsic_satisfiable : ∃ f : IntrinsicFn, IntrinsicPremise f :=
  ⟨intrinsicModel, intrinsicModel_satisfies⟩

theorem iterator_cmp_satisfiable : ∃ f : IteratorCmpFn, IteratorCmpPremise f :=
  ⟨iteratorCmpModel, iteratorCmpModel_satisfies⟩

theorem reference_ord_satisfiable : ∃ f : ReferenceOrdFn, ReferenceOrdPremise f :=
  ⟨referenceOrdModel, referenceOrdModel_satisfies⟩

theorem compare_pair_satisfiable :
    ∃ (fc : IteratorCmpFn) (fo : ReferenceOrdFn),
      IteratorCmpPremise fc ∧ ReferenceOrdPremise fo :=
  ⟨iteratorCmpModel, referenceOrdModel, iteratorCmpModel_satisfies, referenceOrdModel_satisfies⟩

universe t

theorem first_mut_satisfiable : ∃ f : FirstMutFn.{t}, FirstMutPremise f :=
  ⟨firstMutModel, fun _ => ⟨_, rfl, by split <;> intros <;> rfl⟩⟩

#print axioms first_mut_satisfiable
#print axioms radix_pos
#print axioms limb_sum_lt_radix_sq
#print axioms intrinsicModel_satisfies
#print axioms exhausts_deterministic
#print axioms cmpOutcome_unique
#print axioms iteratorCmpModel_satisfies
#print axioms referenceOrdModel_satisfies
#print axioms intrinsic_satisfiable
#print axioms iterator_cmp_satisfiable
#print axioms reference_ord_satisfiable
#print axioms compare_pair_satisfiable

end Feelite.ExactComparisonPremiseModels
