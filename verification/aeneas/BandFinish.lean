import BandSurvivors

namespace Feelite.BandWalk

open Aeneas Aeneas.Std Result
open BandSplitExtract
open BandSplitExtract.eval.builtin_aggregate
open BandGrouping (Iter test advance)
open SumGroupsSpec (Decimal kept)
open SignedSumAccumulatorSpec (Coeff)
open DivisionProof (checked)
open DivisionSpec (FitsStorage)
open SumAcrossBandsSpec (view)
open feelite_decnum.wide (Wide)
open FoldBandExtract.eval.builtin_aggregate (fold_band merge)
open BandGuard (Abs)

noncomputable section

def iterOf (rows : Table) : alloc.vec.into_iter.IntoIter Wide := rows

theorem iter_of (rows : Table) : alloc.vec.IntoIteratorVec.into_iter rows = .ok (iterOf rows) := rfl

abbrev take := alloc.vec.into_iter.IteratorIntoIter.next (T := Wide)
abbrev makeZero := FoldBandExtract.feelite_decnum.wide.Wide.Insts.CoreDefaultDefault.default

private theorem no_more (rows : Table) (empty : rows.val = []) :
    take (iterOf rows) = .ok (none, iterOf rows) := by
  simp only [take, iterOf, alloc.vec.into_iter.IteratorIntoIter.next]
  split <;> simp_all

private theorem more (rows : Table) {x : Wide} {xs : List Wide} (h : rows.val = x :: xs) :
    ∃ rest : Table, take (iterOf rows) = .ok (some x, iterOf rest) ∧ rest.val = xs := by
  have bound := rows.property
  rw [h, List.length_cons] at bound
  refine ⟨alloc.vec.Vec.from xs (by omega), ?_, alloc.vec.Vec.from_val ..⟩
  simp only [take, iterOf, alloc.vec.into_iter.IteratorIntoIter.next]
  split <;> simp_all

private theorem end_loop (rows : Table) (empty : rows.val = []) (work : Coeff) (v : Wide) :
    expanded_sum_loop1 (iterOf rows) work v = .ok v := by
  unfold expanded_sum_loop1
  rw [loop.eq_1]
  simp only [expanded_sum_loop1.body, no_more rows empty, Std.bind_ok, Std.uncurry_apply_pair]

private theorem last_merge (rows : Table) (work : Coeff) (x y v : Wide)
    (eq : rows.val = [y]) (read : y.read = .ok (view y))
    {next : Coeff} (run : merge x (view y) work = .ok (v, next)) :
    expanded_sum_loop1 (iterOf rows) work x = .ok v := by
  obtain ⟨rest, pop, empty⟩ := more rows eq
  unfold expanded_sum_loop1
  rw [loop.eq_1]
  simp only [expanded_sum_loop1.body, pop, Std.bind_ok, Std.uncurry_apply_pair, read, run]
  exact end_loop rest empty next v

theorem finished (live : Table) (work next : Coeff) (out : Wide)
    (done : match live.val with
      | [] => makeZero = .ok out ∧ next = work
      | [x] => out = x ∧ next = work
      | [x, y] => y.read = .ok (view y) ∧ merge x (view y) work = .ok (out, next)
      | _ => False) :
    finish work live = .ok (.Ok out) := by
  rcases h : live.val with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩ <;> rw [h] at done
  · have start :
        core.option.Option.unwrap_or_default
          BandSplitExtract.feelite_decnum.wide.Wide.Insts.CoreDefaultDefault none = .ok out :=
      done.1
    simp only [finish, iter_of, no_more live h, start,
      end_loop live h, Std.bind_ok, Std.uncurry_apply_pair]
  · obtain ⟨tail, pop, empty⟩ := more live h
    rw [done.1]
    simp only [finish, iter_of, pop, core.option.Option.unwrap_or_default,
      end_loop tail empty, Std.bind_ok, Std.uncurry_apply_pair]
  · obtain ⟨tail, pop, one⟩ := more live h
    have final := last_merge tail work x y out one done.1 done.2
    simp only [finish, iter_of, pop, core.option.Option.unwrap_or_default,
      final, Std.bind_ok, Std.uncurry_apply_pair]
  · exact False.elim done

theorem checked_live (abs : Abs) {q : ℚ} {purpose : SumPurpose}
    {work : Coeff} {rows : Table} {out : Wide} (wc : SumSpanRejectionSpec.WideCall rows.val q)
    (result : finish work rows = .ok (.Ok out)) :
    check purpose work rows = .ok (.Ok out) ∨
      purpose = .Exact ∧ ¬ FitsStorage q ∧ check purpose work rows = .ok failed := by
  have deref : (alloc.vec.Vec.deref rows).val = rows.val := Slice.from_val _ _
  obtain ⟨hit, run, impossible⟩ := BandGuard.wide_test abs (q := q) (alloc.vec.Vec.deref rows)
    (by rw [deref]; exact wc)
  cases purpose with
  | Rounded _ =>
    left
    simp only [check, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, result]
  | Exact =>
    cases hit with
    | false =>
      left
      simp only [check, Std.bind_ok, ↓reduceIte, run, Bool.false_eq_true, result]
    | true =>
      refine .inr ⟨rfl, impossible rfl, ?_⟩
      simp only [check, Std.bind_ok, ↓reduceIte, run]

end

end Feelite.BandWalk
