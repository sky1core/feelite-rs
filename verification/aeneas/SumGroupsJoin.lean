import SumGroupsSpec
import SumBandFoldProof

namespace Feelite.SumGroups

open SumGroupsSpec
open Aeneas.Std

theorem satisfiable : SumGroupsSpec.Satisfiable := by
  let diff (a b : I64) : Result U64 :=
    .ok (U64.ofNatCore (a.val - b.val).natAbs (by
      have ha := a.hBounds
      have hb := b.hBounds
      change -(2 ^ 63 : Int) ≤ a.val ∧ a.val < 2 ^ 63 at ha
      change -(2 ^ 63 : Int) ≤ b.val ∧ b.val < 2 ^ 63 at hb
      change (a.val - b.val).natAbs < 2 ^ 64
      omega))
  let cast (n : U32) : Result I64 :=
    .ok (I64.ofIntCore n.val (by
      have fits := U32.lt_succ_max n
      change -(2 ^ 63 : Int) ≤ (n.val : Int) ∧ (n.val : Int) < 2 ^ 63
      omega))
  exact ⟨⟨DecimalPadding.model DivisionSpec.coefficientValue DivisionCorePremises.encode256,
    diff, cast,
    DecimalPadding.model_removesZeros _ _ DivisionCorePremises.coefficientValue_lt
      (fun _ => DivisionCorePremises.coefficientValue_encode256),
    fun _ _ => ⟨_, rfl, U64.ofNatCore_val_eq _⟩,
    fun _ => ⟨_, rfl, I64.ofInt_val_eq _⟩⟩, SumBandFold.satisfiable⟩

theorem convert : SumGroupsSpec.ConvertStatement := by
  intro pad c xs
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := pad c x
    obtain ⟨ys, rest⟩ := ih
    exact ⟨y :: ys, .cons hy rest⟩

theorem run : SumGroupsSpec.RunStatement := by
  intro trace origin c g bound band
  obtain ⟨path, _⟩ := SumBandFold.statement c g bound band
  exact trace 0 SumBandFoldSpec.zero g (SumBandFoldSpec.Final g) (Produced g) path
    (fun out reach final => ⟨reach, final, origin g out reach⟩)

theorem outputs : SumGroupsSpec.OutputStatement := by
  intro gs
  induction gs with
  | nil => exact fun _ => ⟨[], .nil⟩
  | cons g gs ih =>
    intro h
    obtain ⟨out, hout⟩ := (h g List.mem_cons_self).2
    obtain ⟨os, rest⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact ⟨out :: os, .cons hout rest⟩

private theorem group_length {gs : List Group} {g : Group} (h : g ∈ gs) :
    g.length ≤ gs.flatten.length := by
  induction gs with
  | nil => cases h
  | cons a gs ih =>
    rw [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.le_add_right ..
    · exact (ih mem).trans (Nat.le_add_left ..)

theorem composed (pad : PaddingStatement) (sort : OrderStatement) (filter : TermsStatement)
    (pair : PairStatement) (split : PartitionStatement) (trace : TraceStatement)
    (origin : OriginStatement) (sum : SumStatement) (apart : SeparateStatement) :
    Statement := by
  intro c xs bound
  refine ⟨convert pad c.1 xs, ?_⟩
  intro ys converted
  refine ⟨sort ys, ?_⟩
  intro zs sorted
  obtain ⟨length, value, reduced⟩ := filter xs ys zs converted sorted
  refine ⟨length, value, reduced, pair zs reduced, split zs sorted.2, ?_⟩
  intro gs partition
  have computed : ∀ g ∈ gs, Computed g := by
    intro g hg
    have size := group_length hg
    rw [partition.1] at size
    exact run trace origin c.2 g (size.trans (length.trans bound)) (partition.2.1 g hg).2
  refine ⟨computed, outputs gs computed, ?_⟩
  intro os produced
  obtain ⟨total, empty, live⟩ := sum gs os produced
  rw [partition.1, value] at total
  exact ⟨total, empty, live, apart gs os produced partition.2.2⟩

end Feelite.SumGroups
