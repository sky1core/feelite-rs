import BoundarySpec
import Mathlib.Data.List.TakeWhile

namespace Feelite.ModeRuns

open BoundarySpec (Number)
open RestatementView (stored)

local notation "value" => (fun n => BoundarySpec.value (stored n))

noncomputable section

abbrev Run := Number × ℕ

def same (x y : Number) : Bool := decide (value y = value x)

def runs : List Number → List Run
  | [] => []
  | x :: xs => (x, (xs.takeWhile (same x)).length + 1) :: runs (xs.dropWhile (same x))
termination_by xs => xs.length
decreasing_by
  have := (List.dropWhile_sublist (l := xs) (same x)).length_le
  simp only [List.length_cons]
  omega

def bucket (q : ℚ) (xs : List Number) := xs.filter (fun x => decide (value x = q))

def entries (q : ℚ) (rs : List Run) := rs.filter (fun r => decide (value r.1 = q))

private def summary (xs : List Number) : List Run :=
  xs.take 1 |>.map (fun x => (x, xs.length))

private theorem splitGroup {x : Number} {xs : List Number}
    (h : (x :: xs).Pairwise (fun a b => value a ≤ value b)) :
    (∀ y ∈ xs.takeWhile (same x), value y = value x) ∧
    (∀ y ∈ xs.dropWhile (same x), value x < value y) := by
  constructor
  · have ht : (xs.takeWhile (same x)).takeWhile (same x) = xs.takeWhile (same x) := by
      simp [List.takeWhile_takeWhile]
    simpa [same] using List.takeWhile_eq_self_iff.mp ht
  · have hs := h.sublist (List.Sublist.cons_cons x (List.dropWhile_sublist (same x)))
    have hn := List.head?_dropWhile_not (same x) xs
    cases heq : xs.dropWhile (same x) with
    | nil => simp
    | cons y ys =>
      rw [heq] at hs hn
      simp only [List.pairwise_cons] at hs
      simp [same] at hn
      have hxy := lt_of_le_of_ne (hs.1 y (by simp)) (Ne.symm hn)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact lt_of_lt_of_le hxy (hs.2.1 z hz)

private theorem indexed (ys : List Number) (h : ys.Pairwise (fun a b => value a ≤ value b)) :
    (runs ys).Pairwise (fun a b => value a.1 < value b.1) ∧
    ∀ q, entries q (runs ys) = summary (bucket q ys) := by
  induction ys using runs.induct with
  | case1 => simp [runs, entries, summary, bucket]
  | case2 x xs ih =>
    let rest := xs.dropWhile (same x)
    let group := x :: xs.takeWhile (same x)
    have decomp : group ++ rest = x :: xs := by simp [group, rest]
    obtain ⟨ordered, counts⟩ := ih ((List.pairwise_cons.mp h).2.sublist (List.dropWhile_sublist _))
    obtain ⟨he, hl⟩ := splitGroup h
    have whole : ∀ y ∈ group, value y = value x := by simpa [group] using he
    have later : ∀ r ∈ runs rest, value x < value r.1 := by
      intro r hr
      have hr' : r ∈ entries (value r.1) (runs rest) := List.mem_filter.mpr ⟨hr, by simp⟩
      rw [counts] at hr'
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp hr'
      rw [← heq]
      exact hl y (List.mem_filter.mp (List.mem_of_mem_take hy)).1
    rw [runs]
    refine ⟨List.pairwise_cons.mpr ⟨later, ordered⟩, ?_⟩
    intro q
    have eq : bucket q (x :: xs) = bucket q group ++ bucket q rest := by
      rw [← decomp, bucket, List.filter_append]; rfl
    rw [eq]
    by_cases hx : value x = q
    · subst q
      have hg : bucket (value x) group = group :=
        List.filter_eq_self.mpr (by simpa using whole)
      have hr : bucket (value x) rest = [] :=
        List.filter_eq_nil_iff.mpr (fun y hy => by simp [(hl y hy).ne'])
      have none : entries (value x) (runs rest) = [] :=
        List.filter_eq_nil_iff.mpr (fun r hr => by simp [(later r hr).ne'])
      rw [hg, hr, List.append_nil, entries, List.filter_cons_of_pos (by simp)]
      unfold entries at none
      rw [none]
      simp [summary, group]
    · have hg : bucket q group = [] :=
        List.filter_eq_nil_iff.mpr (fun y hy => by simp [whole y hy, hx])
      rw [hg, List.nil_append, entries, List.filter_cons_of_neg (by simp [hx])]
      exact counts q

def maximum (rs : List Run) : ℕ := (rs.map Prod.snd).max?.getD 0

def select (n : ℕ) (rs : List Run) : List Number :=
  (rs.filter (fun r => decide (r.2 = n))).map Prod.fst

def Modes (xs out : List Number) : Prop :=
  (out.map value).Pairwise (· < ·) ∧
    ∃ n : ℕ, (∀ q, (bucket q xs).length ≤ n) ∧
      (xs ≠ [] → 0 < n ∧ ∃ q, (bucket q xs).length = n) ∧
      ∀ q, bucket q out = if (bucket q xs).length = n then (bucket q xs).take 1 else []

private theorem bounds {xs : List Number} {rs : List Run}
    (counts : ∀ q, entries q rs = summary (bucket q xs)) :
    (∀ q, (bucket q xs).length ≤ maximum rs) ∧
    (xs ≠ [] → 0 < maximum rs ∧ ∃ q, (bucket q xs).length = maximum rs) := by
  have mem : ∀ q, bucket q xs ≠ [] → (bucket q xs).length ∈ rs.map Prod.snd := by
    intro q hn
    have hq := counts q
    cases hg : bucket q xs with
    | nil => contradiction
    | cons y ys =>
      rw [hg] at hq
      have hy : (y, (y :: ys).length) ∈ entries q rs := by rw [hq]; simp [summary]
      exact List.mem_map.mpr ⟨_, (List.mem_filter.mp hy).1, rfl⟩
  have upper : ∀ q, (bucket q xs).length ≤ maximum rs := by
    intro q
    by_cases hn : bucket q xs = []
    · simp [hn]
    have hm := mem q hn
    unfold maximum
    cases h : (rs.map Prod.snd).max? with
    | none => simp [List.max?_eq_none_iff.mp h] at hm
    | some m => exact (List.max?_eq_some_iff.mp h).2 _ hm
  refine ⟨upper, ?_⟩
  intro hn
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs hn
  have hx' : x ∈ bucket (value x) xs := List.mem_filter.mpr ⟨hx, by simp⟩
  have pos := lt_of_lt_of_le (List.length_pos_of_mem hx') (upper (value x))
  refine ⟨pos, ?_⟩
  have hm : maximum rs ∈ rs.map Prod.snd := by
    unfold maximum at pos ⊢
    cases h : (rs.map Prod.snd).max? with
    | none => simp [h] at pos
    | some m => exact List.max?_mem h
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
  refine ⟨value r.1, ?_⟩
  have hr' : r ∈ entries (value r.1) rs := List.mem_filter.mpr ⟨hr, by simp⟩
  rw [counts] at hr'
  obtain ⟨_, _, eq⟩ := List.mem_map.mp hr'
  exact (congrArg Prod.snd eq).trans he

theorem correct {xs ys : List Number}
    (sorted : (ys.map value).Pairwise (· ≤ ·))
    (stable : ∀ q, bucket q ys = bucket q xs) :
    Modes xs (select (maximum (runs ys)) (runs ys)) := by
  obtain ⟨ordered, h⟩ := indexed ys (List.pairwise_map.mp sorted)
  have counts : ∀ q, entries q (runs ys) = summary (bucket q xs) :=
    fun q => (h q).trans (congrArg summary (stable q))
  obtain ⟨upper, attains⟩ := bounds counts
  refine ⟨List.pairwise_map.mpr (List.pairwise_map.mpr (ordered.filter _)),
    maximum (runs ys), upper, attains, ?_⟩
  intro q
  rw [bucket, select, List.filter_map, List.filter_comm]
  have hq := counts q
  unfold entries at hq
  simp only [Function.comp_def, hq]
  cases bucket q xs with
  | nil => simp [summary]
  | cons x tail => simp [summary, List.filter_cons]; split <;> rfl

end
end Feelite.ModeRuns
