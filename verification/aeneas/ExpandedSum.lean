import BandFinish
import Batteries.Tactic.OpenPrivate

namespace Feelite.ExpandedSum

open Aeneas Aeneas.Std Result
open SumGroupsSpec (Decimal Group Converted Arranged Partition Outputs Produced kept)
open SumBandFoldSpec (Band total zero)
open SumSpanRejectionSpec (Ready)
open SumAcrossBandsSpec (Run Final)
open DivisionSpec (exactValue FitsStorage)
open DecimalStorage (Fits)
open feelite_decnum.wide (Wide)
open BandSplitExtract.eval.builtin_aggregate (expanded_sum SumPurpose)
open BandWalk (entry visit failed)
open BandGrouping (advance next_group)
open BandGuard (Abs)
open private fresh from BandFolding
open private subtotal from BandMerge

noncomputable section

def Prepared (xs ys zs : Group) (out : Wide) : Prop :=
  ∃ gs os, Ready xs ys zs gs os ∧ Run ((kept os).headD zero) (kept os).tail out

theorem final (c : SumGroupsSpec.Contracts) {xs ys zs : Group}
    (len : xs.length ≤ 2 ^ 20) (valid : ∀ x ∈ xs, Fits 76 (exactValue x))
    {out : Wide} (prep : Prepared xs ys zs out) : Final xs.length 151 (total xs) out := by
  obtain ⟨gs, os, ready, run⟩ := prep
  exact ((DecimalSum.grouped c xs len valid).2 _ _ _ _ ready).2.2.2.2 out run

private def stop := Slice.from ([] : Group) (by simp)

private theorem last (s : Slice Decimal) (ne : s.val ≠ []) (b : Band s.val) :
    advance (s, ()) = .ok (some s, stop, ()) ∧ advance (stop, ()) = .ok (none, stop, ()) := by
  have e : stop.val = [] := Slice.from_val ..
  exact ⟨next_group s s stop (by rw [e, List.append_nil]) ne b
    (by simp [SumGroupsSpec.Apart, e]), BandGrouping.empty _ e⟩

private theorem single (a : Wide) (g : Group) (p : Produced g a) :
    Run ((kept [a]).headD zero) (kept [a]).tail a := by
  by_cases h : a.words.val = []
  · obtain ⟨neg, exp⟩ := p.2.1.1.2.2 h
    have words : a.words = SignedSumAccumulatorSpec.empty := alloc.vec.Vec.ext _ _ (h.trans
      (alloc.vec.Vec.from_val _ _).symm)
    have eq : a = zero := by
      cases a
      simp only [zero] at *
      congr
    simpa [kept, h, Run] using eq
  · simp [kept, h, Run]

private theorem two (c : SumGroupsSpec.Contracts) (abs : Abs) {xs ys : Group}
    (s t u : Slice Decimal) (purpose : SumPurpose)
    (len : xs.length ≤ 2 ^ 20) (valid : ∀ x ∈ xs, Fits 76 (exactValue x))
    (converted : Converted xs ys) (arranged : Arranged ys s.val)
    (part : Partition s.val [t.val, u.val]) :
    (∃ out, visit s purpose = .ok (.Ok out) ∧ Prepared xs ys s.val out) ∨
      purpose = .Exact ∧ ¬ FitsStorage (total xs) ∧ visit s purpose = .ok failed := by
  have data : s.val = t.val ++ u.val := by simpa using part.1.symm
  have away := (List.pairwise_cons.mp part.2.2).1 u.val (by simp)
  obtain ⟨nt, bt⟩ := part.2.1 t.val (by simp)
  obtain ⟨nu, bu⟩ := part.2.1 u.val (by simp)
  have left := next_group s t u data nt bt away
  have right := (last u nu bu).1
  obtain ⟨a, b, tmp, work, first, second, wa, wb, outputs, _, wc, out, next, _, run, finish⟩ :=
    BandMerge.two_run c t u len valid converted arranged part (alloc.vec.Vec.new U64)
  obtain ⟨live, collect, eq⟩ :=
    BandWalk.captured purpose s.len u stop (Slice.from_val ..) tmp work a b wa second wb
  have path : visit s purpose = BandWalk.check purpose work live := by
    simp only [visit, BandSplitExtract.core.slice.Slice.chunk_by, Std.bind_ok, left, first, right,
      Std.uncurry_apply_pair, collect]
  rw [eq.symm] at wc finish
  rcases BandWalk.checked_live abs (purpose := purpose) wc (BandWalk.finished live work next out finish)
      with done | error
  · exact .inl ⟨out, path.trans done, _, _, ⟨converted, arranged, part, outputs⟩, run⟩
  · exact .inr ⟨error.1, error.2.1, path.trans error.2.2⟩

theorem evaluate (c : SumGroupsSpec.Contracts) (abs : Abs) {xs ys : Group}
    (s : Slice Decimal) (purpose : SumPurpose)
    (len : xs.length ≤ 2 ^ 20) (valid : ∀ x ∈ xs, Fits 76 (exactValue x))
    (converted : Converted xs ys) (arranged : Arranged ys s.val) :
    (∃ out, expanded_sum s purpose = .ok (.Ok out) ∧ Prepared xs ys s.val out) ∨
      purpose = .Exact ∧ ¬ FitsStorage (total xs) ∧ expanded_sum s purpose = .ok failed := by
  have pair := ((SumSpanRejection.statement c xs len).2 ys s.val converted arranged).1
  rcases entry abs s purpose pair with proceed | error
  · rw [proceed]
    obtain ⟨gs, part⟩ := SumGroups.partition s.val arranged.2
    have count := BandMerge.band_count valid converted arranged part
    rcases gs with _ | ⟨g, _ | ⟨h, _ | ⟨k, rest⟩⟩⟩
    · have nil : s.val = [] := part.1.symm
      refine .inl ⟨zero, ?_, [], [], ⟨converted, arranged, part, .nil⟩, ?_⟩
      · simp only [visit, BandSplitExtract.core.slice.Slice.chunk_by, Std.bind_ok,
          BandGrouping.empty s nil, Std.uncurry_apply_pair, fresh c.2]
      · simp [kept, Run]
    · have eq : g = s.val := by simpa using part.1
      subst g
      obtain ⟨ne, band⟩ := part.2.1 s.val (by simp)
      obtain ⟨first, endCall⟩ := last s ne band
      have small := (SumGroups.terms_correct xs ys s.val converted arranged).1.trans len
      obtain ⟨a, work, call, prod, _⟩ := subtotal c.2 s small band (alloc.vec.Vec.new U64)
      refine .inl ⟨a, ?_, [s.val], [a], ⟨converted, arranged, part, .cons prod .nil⟩, single a _ prod⟩
      simp only [visit, BandSplitExtract.core.slice.Slice.chunk_by, Std.bind_ok, first, call,
        endCall, Std.uncurry_apply_pair]
    · have bound := s.property
      rw [← part.1] at bound
      simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil] at bound
      let t := Slice.from g (by omega)
      let u := Slice.from h (by omega)
      exact two c abs s t u purpose len valid converted arranged (by
        simpa only [t, u, Slice.from_val] using part)
    · simp at count
  · exact .inr error

end

end Feelite.ExpandedSum

#print axioms Feelite.ExpandedSum.evaluate
