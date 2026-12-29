import BandGrouping
import BandGuard

namespace Feelite.BandWalk

open Aeneas Aeneas.Std Result
open BandSplitExtract
open BandSplitExtract.eval.builtin_aggregate
open BandGrouping (Iter test advance)
open SumGroupsSpec (Decimal Group kept)
open SignedSumAccumulatorSpec (Coeff)
open DivisionSpec (FitsStorage)
open feelite_decnum.wide (Wide)
open feelite_decnum.fixed_exact.normalized (FixedExactError separated_fixed_sum_cannot_fit)
open FoldBandExtract.eval.builtin_aggregate (fold_band)
open BandGuard (Abs)

noncomputable section

abbrev Answer := core.result.Result Wide FixedExactError
abbrev failed : Answer := .Err .Unrepresentable
abbrev Table := alloc.vec.Vec Wide
abbrev stream := core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator (Slice Decimal)
abbrev groups := core.slice.iter.ChunkBy.Insts.CoreIterTraitsIteratorIteratorSharedASlice test

def finish (scratch : Coeff) (live : Table) : Result Answer := do
  let it ← alloc.vec.IntoIteratorVec.into_iter live
  let (first, rest) ← alloc.vec.into_iter.IteratorIntoIter.next it
  let acc ← core.option.Option.unwrap_or_default
    BandSplitExtract.feelite_decnum.wide.Wide.Insts.CoreDefaultDefault first
  let total ← expanded_sum_loop1 rest scratch acc
  ok (.Ok total)

def check (purpose : SumPurpose) (scratch : Coeff) (live : Table) : Result Answer := do
  let precise ←
    match purpose with
    | .Exact => ok true
    | .Rounded _ => ok false
  if precise then
    let hit ← separated_sum_cannot_fit (alloc.vec.Vec.deref live)
    if hit then ok failed else finish scratch live
  else finish scratch live

def collect (purpose : SumPurpose) (size : Usize) (first : Wide) (scratch : Coeff)
    (next : Slice Decimal) (it : Iter) : Result Answer := do
  let rows := alloc.vec.Vec.with_capacity Wide size
  let words ← first.coefficient_words
  let empty ← core.slice.Slice.is_empty words
  let initial ← if empty then ok rows else alloc.vec.Vec.push rows first
  let one ← BandSplitExtract.once next
  let chain ← core.iter.traits.iterator.Iterator.chain.default stream
    (core.iter.traits.collect.IntoIterator.Blanket groups) one it
  let (last, live) ← expanded_sum_loop0 chain scratch initial
  check purpose last live

def visit (s : Slice Decimal) (purpose : SumPurpose) : Result Answer := do
  let bands ← core.slice.Slice.chunk_by test s ()
  let (o, bands1) ← advance bands
  match o with
  | none =>
    let w ← FoldBandExtract.feelite_decnum.wide.Wide.Insts.CoreDefaultDefault.default
    ok (.Ok w)
  | some first =>
    let (a, scratch) ← fold_band first (alloc.vec.Vec.new U64)
    let (o1, bands2) ← advance bands1
    match o1 with
    | none => ok (.Ok a)
    | some next => collect purpose (Slice.len s) a scratch next bands2

def start (s : Slice Decimal) (purpose : SumPurpose) : Result Answer := do
  match purpose with
  | .Exact =>
    if Slice.len s = 2#usize then
      let x ← Slice.index_usize s 0#usize
      let y ← Slice.index_usize s 1#usize
      let diff ← feelite_decnum.wide.mean.exponent_gap y.exponent x.exponent
      let gap ← feelite_decnum.core.num.I128.unsigned_abs diff
      let hit ← separated_fixed_sum_cannot_fit gap
      if hit then ok failed else visit s purpose
    else visit s purpose
  | .Rounded _ => visit s purpose

theorem body (s : Slice Decimal) (purpose : SumPurpose) :
    expanded_sum s purpose = start s purpose := by
  cases purpose <;> rfl

theorem entry (abs : Abs) {q : ℚ} (s : Slice Decimal) (purpose : SumPurpose)
    (pair : SumSpanRejectionSpec.PairCall s.val q) :
    expanded_sum s purpose = visit s purpose ∨
    purpose = .Exact ∧ ¬ FitsStorage q ∧ expanded_sum s purpose = .ok failed := by
  rw [body]
  cases purpose with
  | Rounded _ => exact .inl rfl
  | Exact =>
    rw [start]
    split
    · rename_i eq
      have h : s.val.length = 2 := by
        have len := congrArg (fun v : Usize => v.val) eq
        rw [Slice.len_val] at len
        exact len
      obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp h
      obtain ⟨first, second⟩ := BandGuard.first_two hxy
      obtain ⟨k, hit, gap, rule, _, impossible⟩ := pair x y hxy
      obtain ⟨d, diff, mag⟩ := BandGuard.distance abs gap
      simp only [first, second, diff, mag, rule, Std.bind_ok]
      cases hit with
      | false => exact .inl rfl
      | true => exact .inr ⟨trivial, impossible rfl, rfl⟩
    · exact .inl rfl

end

end Feelite.BandWalk
