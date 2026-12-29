import BandFolding
import DecimalSumSpan
import SumGroupsProof
import Batteries.Tactic.OpenPrivate

namespace Feelite.BandMerge

open Aeneas Aeneas.Std
open SumAcrossBandsSpec (Plan Edge view Final)
open SumBandFoldSpec (Scratch needed total)
open SumGroupsSpec (Group Converted Arranged Partition Produced Outputs kept)
open SignedSumAccumulatorSpec (Coeff)
open DivisionSpec (FixedExactDecimal exactValue)
open DecimalStorage (Fits)
open feelite_decnum
open wide (Wide)
open FoldBandExtract.eval.builtin_aggregate (merge fold_band)
open private reduced_bounds converted_fits from DecimalSumSpan
open private fresh from BandFolding

theorem step {n d i : Nat} {a b : Wide} {p : wide.mean.RightAlignment} {Q : Wide → Prop}
    (plan : Plan n d a b p)
    (advance : ∀ work, Scratch (view b) p work →
      ∃ rhs out, Edge n d i a b p work rhs out ∧ Q out)
    (scratch : Coeff) :
    ∃ out next, merge a (view b) scratch = .ok (out, next) ∧ Q out := by
  have bound : needed (view b) p ≤ Usize.max := by
    have bytes := plan.bytes
    omega
  apply BandFolding.merge_step plan.left plan.align plan.sign bound _ scratch
  intro work space
  obtain ⟨rhs, out, edge, done⟩ := advance work space
  exact ⟨rhs, out, edge.prepared, edge.add, done⟩

theorem band_count {xs ys zs : Group} {gs : List Group}
    (valid : ∀ x ∈ xs, Fits 76 (exactValue x)) (converted : Converted xs ys)
    (arranged : Arranged ys zs) (partition : Partition zs gs) : gs.length ≤ 2 := by
  have reduced := (SumGroups.terms_correct xs ys zs converted arranged).2.2
  have pick : ∀ g ∈ gs, ∃ z ∈ g, -76 ≤ z.exponent.val ∧ z.exponent.val < 76 := by
    intro g hg
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil g (partition.2.1 g hg).1
    have inZs : z ∈ zs := partition.1 ▸ List.mem_flatten.mpr ⟨g, hg, hz⟩
    have inYs := (List.mem_filter.mp (arranged.1.mem_iff.mp inZs)).1
    exact ⟨z, hz, reduced_bounds z (reduced z inZs) (converted_fits converted valid z inYs)⟩
  rcases gs with _ | ⟨g, _ | ⟨h, _ | ⟨k, rest⟩⟩⟩
  · decide
  · simp
  · simp
  obtain ⟨x, hx, lo, _⟩ := pick g (by simp)
  obtain ⟨y, hy, _⟩ := pick h (by simp)
  obtain ⟨z, hz, _, hi⟩ := pick k (by simp)
  obtain ⟨left, tail⟩ := List.pairwise_cons.mp partition.2.2
  have xy := left h (by simp) x hx y hy
  have yz := (List.pairwise_cons.mp tail).1 k (by simp) y hy z hz
  omega

private theorem subtotal (c : SumBandFoldSpec.Contracts) (s : Slice FixedExactDecimal)
    (length : s.val.length ≤ 2 ^ 20) (band : SumBandFoldSpec.Band s.val) (scratch : Coeff) :
    ∃ a work, fold_band s scratch = .ok (a, work) ∧ Produced s.val a ∧
      wide.Wide.coefficient_words a = .ok a.words.slice := by
  have path := (SumGroups.run SumGroups.trace SumGroups.origin c s.val length band).1
  obtain ⟨a, work, call, done⟩ := BandFolding.traced c s length scratch path
  have deref : Aeneas.Std.alloc.vec.Vec.deref a.words = a.words.slice := Slice.val_from _ _
  exact ⟨a, work, call, done, by rw [wide.Wide.coefficient_words, deref]⟩

theorem two_run (c : SumGroupsSpec.Contracts) {xs ys zs : Group}
    (s t : Slice FixedExactDecimal) (len : xs.length ≤ 2 ^ 20)
    (valid : ∀ x ∈ xs, Fits 76 (exactValue x)) (converted : Converted xs ys)
    (arranged : Arranged ys zs) (partition : Partition zs [s.val, t.val]) (scratch : Coeff) :
    ∃ a b tmp work,
      fold_band s scratch = .ok (a, tmp) ∧ fold_band t tmp = .ok (b, work) ∧
      wide.Wide.coefficient_words a = .ok a.words.slice ∧
      wide.Wide.coefficient_words b = .ok b.words.slice ∧
      SumGroupsSpec.Outputs [s.val, t.val] [a, b] ∧
      SumSpanRejectionSpec.PairCall zs (total xs) ∧ SumSpanRejectionSpec.WideCall (kept [a, b]) (total xs) ∧
      ∃ out next, Final xs.length 151 (total xs) out ∧
      SumAcrossBandsSpec.Run ((kept [a, b]).headD SumBandFoldSpec.zero) (kept [a, b]).tail out ∧
      match kept [a, b] with
      | [] => FoldBandExtract.feelite_decnum.wide.Wide.Insts.CoreDefaultDefault.default =
          .ok out ∧ next = work
      | [x] => out = x ∧ next = work
      | [x, y] => wide.Wide.read y = .ok (view y) ∧ merge x (view y) work = .ok (out, next)
      | _ => False := by
  have length : s.val.length + t.val.length ≤ 2 ^ 20 := by
    have size := (SumGroups.terms_correct xs ys zs converted arranged).1.trans len
    rw [← partition.1] at size
    simpa using size
  obtain ⟨a, tmp, first, pa, wa⟩ :=
    subtotal c.2 s (by omega) (partition.2.1 s.val (by simp)).2 scratch
  obtain ⟨b, work, second, pb, wb⟩ :=
    subtotal c.2 t (by omega) (partition.2.1 t.val (by simp)).2 tmp
  have outputs : Outputs [s.val, t.val] [a, b] := .cons pa (.cons pb .nil)
  have ready : SumSpanRejectionSpec.Ready xs ys zs [s.val, t.val] [a, b] :=
    ⟨converted, arranged, partition, outputs⟩
  obtain ⟨pair, wideCall, result⟩ := (DecimalSum.grouped c xs len valid).2 _ _ _ _ ready
  have small := (DecimalSum.bands c len valid ready).1
  refine ⟨a, b, tmp, work, first, second, wa, wb, outputs, pair, wideCall, ?_⟩
  generalize kept [a, b] = live at result small ⊢
  rcases live with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · exact ⟨SumBandFoldSpec.zero, work, result.1, by simp [SumAcrossBandsSpec.Run], fresh c.2, rfl⟩
  · exact ⟨x, work, result.1, by simp [SumAcrossBandsSpec.Run], rfl, rfl⟩
  · have trace := result.1
    simp only [List.headD_cons, List.tail_cons, SumAcrossBandsSpec.Trace] at trace
    obtain ⟨p, plan, _, advance⟩ := trace
    let Q := fun z => Final xs.length 151 (total xs) z ∧ SumAcrossBandsSpec.Run x [y] z
    have more : ∀ scratch, Scratch (view y) p scratch →
        ∃ rhs out, Edge xs.length 151 0 x y p scratch rhs out ∧ Q out := by
      intro scratch room
      obtain ⟨rhs, out, edge, final⟩ := advance scratch room
      refine ⟨rhs, out, edge, final, ?_⟩
      rw [SumAcrossBandsSpec.Run]
      exact ⟨p, scratch, rhs, out, plan.align, room, edge.prepared, edge.add,
        by rw [SumAcrossBandsSpec.Run]⟩
    obtain ⟨out, next, call, final, run⟩ := step plan more work
    exact ⟨out, next, final, run, plan.right, call⟩
  · simp at small

theorem two (c : SumGroupsSpec.Contracts) {xs ys zs : Group}
    (s t : Slice FixedExactDecimal) (len : xs.length ≤ 2 ^ 20)
    (valid : ∀ x ∈ xs, Fits 76 (exactValue x)) (converted : Converted xs ys)
    (arranged : Arranged ys zs) (partition : Partition zs [s.val, t.val]) (scratch : Coeff) :
    ∃ a b tmp work,
      fold_band s scratch = .ok (a, tmp) ∧ fold_band t tmp = .ok (b, work) ∧
      wide.Wide.coefficient_words a = .ok a.words.slice ∧
      wide.Wide.coefficient_words b = .ok b.words.slice ∧
      SumGroupsSpec.Outputs [s.val, t.val] [a, b] ∧
      SumSpanRejectionSpec.PairCall zs (total xs) ∧ SumSpanRejectionSpec.WideCall (kept [a, b]) (total xs) ∧
      ∃ out next, Final xs.length 151 (total xs) out ∧
      match kept [a, b] with
      | [] => FoldBandExtract.feelite_decnum.wide.Wide.Insts.CoreDefaultDefault.default =
          .ok out ∧ next = work
      | [x] => out = x ∧ next = work
      | [x, y] => wide.Wide.read y = .ok (view y) ∧ merge x (view y) work = .ok (out, next)
      | _ => False := by
  obtain ⟨a, b, tmp, work, first, second, wa, wb, outputs, pair, wc, last, next, final, _, call⟩ :=
    two_run c s t len valid converted arranged partition scratch
  exact ⟨a, b, tmp, work, first, second, wa, wb, outputs, pair, wc, last, next, final, call⟩

end Feelite.BandMerge

#print axioms Feelite.BandMerge.band_count
#print axioms Feelite.BandMerge.two
