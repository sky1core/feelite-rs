import Std
import Init.Data.String.Lemmas.Decode

namespace Feelite.ContextKeys

abbrev Key := List UInt8
abbrev Entry (V : Type) := Key × V
abbrev NameEntry (V : Type) := String × V

def bytes (s : String) : Key := s.toUTF8.data.toList

private theorem list_round_trip (b : ByteArray) : b.data.toList.toByteArray = b :=
  ByteArray.ext (Array.ext' (by simp))

theorem byte_compare_eq_scalar (s t : String) :
    compare (bytes s) (bytes t) = compare s.toList t.toList := by
  rw [String.compare_toList_toList_eq_compare_toByteArray_toByteArray,
      ← List.compare_toByteArray_toByteArray]
  simp [bytes, list_round_trip]

theorem byte_equal_iff (s t : String) : bytes s = bytes t ↔ s = t := by
  constructor
  · intro h
    apply String.toByteArray_inj.mp
    simpa [bytes, list_round_trip] using congrArg List.toByteArray h
  · rintro rfl
    rfl

theorem compare_common_prefix (p a b : Key) :
    compare (p ++ a) (p ++ b) = compare a b := by
  induction p with
  | nil => rfl
  | cons x xs ih => simpa [List.compare_cons_cons, Ordering.then] using ih

theorem proper_prefix_lt (p tail : Key) (h : tail ≠ []) :
    compare p (p ++ tail) = .lt := by
  have he := compare_common_prefix p [] tail
  cases tail with
  | nil => contradiction
  | cons x xs => simpa [List.compare_eq_compareLex, List.compareLex] using he

theorem first_different_byte (p xs ys : Key) (a b : UInt8) (h : a ≠ b) :
    compare (p ++ a :: xs) (p ++ b :: ys) = compare a b := by
  rw [compare_common_prefix, List.compare_cons_cons]
  cases hc : compare a b with
  | lt => rfl
  | gt => rfl
  | eq => exact False.elim (h (beq_iff_eq.mp (Std.compare_eq_eq.mp hc)))

def encodeEntry (p : NameEntry V) : Entry V := (bytes p.1, p.2)
def encodeEntries (ps : List (NameEntry V)) := ps.map encodeEntry

theorem encode_mem_iff (a : NameEntry V) (xs : List (NameEntry V)) :
    encodeEntry a ∈ encodeEntries xs ↔ a ∈ xs := by
  constructor
  · intro h
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp h
    have hn : b.1 = a.1 := (byte_equal_iff _ _).mp (congrArg Prod.fst eq)
    have hv : b.2 = a.2 := congrArg (fun p : Entry V => p.2) eq
    have hab : b = a := Prod.ext hn hv
    exact hab ▸ hb
  · exact List.mem_map_of_mem
def keys (xs : List (Entry V)) := xs.map Prod.fst
theorem encoded_nodup {xs : List (NameEntry V)} (hu : (xs.map Prod.fst).Nodup) :
    (keys (encodeEntries xs)).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    have ⟨hn, ht⟩ := List.nodup_cons.mp (show (a.1 :: xs.map Prod.fst).Nodup from hu)
    refine List.nodup_cons.mpr ⟨?_, ih ht⟩
    intro h
    obtain ⟨b, hb, he⟩ := List.mem_map.mp h
    obtain ⟨c, hc, hbc⟩ := List.mem_map.mp hb
    subst b
    have hk : c.1 = a.1 := (byte_equal_iff _ _).mp he
    exact hn (hk ▸ List.mem_map_of_mem hc)

def Before (a b : Entry V) := a.1 < b.1
def Nondecreasing (a b : Entry V) := a.1 ≤ b.1

def scan : List (Entry V) → List (Entry V) → Option (List (V × V))
  | [], [] => some []
  | a :: as, b :: bs =>
    if a.1 = b.1 then
      (scan as bs).map (List.cons (a.2, b.2))
    else none
  | _, _ => none

def align (xs ys : List (Entry V)) : Option (List (V × V)) :=
  if xs.length = ys.length then scan xs ys else none

def values (xs ys : List (Entry V)) : List (V × V) :=
  (xs.zip ys).map (fun p => (p.1.2, p.2.2))

theorem scan_exact (xs ys : List (Entry V)) :
    scan xs ys = if keys xs = keys ys then some (values xs ys) else none := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [scan, keys, values]
  | cons a as ih =>
    cases ys with
    | nil => simp [scan, keys]
    | cons b bs =>
      by_cases h : a.1 = b.1 <;> by_cases ht : keys as = keys bs <;>
        simp_all [scan, keys, values]

theorem align_exact (xs ys : List (Entry V)) :
    align xs ys = if keys xs = keys ys then some (values xs ys) else none := by
  by_cases hk : keys xs = keys ys
  · have hl : xs.length = ys.length := by simpa [keys] using congrArg List.length hk
    simp [align, scan_exact, hk, hl]
  · simp [align, scan_exact, hk]

def SameKeys (xs ys : List (Entry V)) : Prop :=
  ∀ k, k ∈ keys xs ↔ k ∈ keys ys

private theorem keyOfMem {x : Entry V} {xs : List (Entry V)} (hx : x ∈ xs) :
    x.1 ∈ keys xs :=
  List.mem_map_of_mem hx

private theorem head_le {a : Entry V} {as : List (Entry V)}
    (hs : (a :: as).Pairwise Before) {k : Key} (hk : k ∈ keys (a :: as)) :
    a.1 ≤ k := by
  rcases List.mem_map.mp hk with ⟨z, hz, rfl⟩
  rcases List.mem_cons.mp hz with rfl | hz
  · exact Std.le_refl _
  · exact Std.le_of_lt ((List.pairwise_cons.mp hs).1 _ hz)

private theorem head_not_mem_keys {a : Entry V} {as : List (Entry V)}
    (hs : (a :: as).Pairwise Before) : a.1 ∉ keys as := by
  intro hm
  rcases List.mem_map.mp hm with ⟨z, hz, he⟩
  have hlt : a.1 < z.1 := (List.pairwise_cons.mp hs).1 _ hz
  exact (Std.ne_of_lt hlt) he.symm

theorem sorted_keys_ext {xs ys : List (Entry V)}
    (hx : xs.Pairwise Before) (hy : ys.Pairwise Before) (h : SameKeys xs ys) :
    keys xs = keys ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      have hb : b.1 ∈ keys ([] : List (Entry V)) := (h b.1).mpr (by simp [keys])
      simp [keys] at hb
  | cons a as ih =>
    cases ys with
    | nil =>
      have ha : a.1 ∈ keys ([] : List (Entry V)) := (h a.1).mp (by simp [keys])
      simp [keys] at ha
    | cons b bs =>
      have ha : a.1 ∈ keys (b :: bs) := (h a.1).mp (by simp [keys])
      have hb : b.1 ∈ keys (a :: as) := (h b.1).mpr (by simp [keys])
      have hkey : a.1 = b.1 := Std.le_antisymm (head_le hx hb) (head_le hy ha)
      have ht : SameKeys as bs := by
        intro k
        constructor
        · intro ha
          rcases List.mem_cons.mp ((h k).mp (List.mem_cons_of_mem _ ha)) with hb | hb
          · exact False.elim (head_not_mem_keys hx (by simpa [hkey, hb] using ha))
          · exact hb
        · intro hb
          rcases List.mem_cons.mp ((h k).mpr (List.mem_cons_of_mem _ hb)) with ha | ha
          · exact False.elim (head_not_mem_keys hy (by simpa [hkey, ha] using hb))
          · exact ha
      have he := ih (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2 ht
      simp [keys] at he ⊢
      exact ⟨hkey, he⟩

theorem sorted_align_none {xs ys : List (Entry V)}
    (hx : xs.Pairwise Before) (hy : ys.Pairwise Before) :
    align xs ys = none ↔ ¬ SameKeys xs ys := by
  rw [align_exact]
  constructor
  · intro he hs
    simp [sorted_keys_ext hx hy hs] at he
  · intro hn
    have he : keys xs ≠ keys ys := fun h => hn (fun j => by rw [h])
    simp [he]

theorem sorted_perm_unique {xs ys : List (Entry V)}
    (hx : xs.Pairwise Before) (hy : ys.Pairwise Before) (hp : xs.Perm ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact hp.nil_eq
  | cons a as ih =>
    cases ys with
    | nil => exact hp.symm.nil_eq.symm
    | cons b bs =>
      have hmem : a ∈ b :: bs := hp.mem_iff.mp (by simp)
      have he : keys (a :: as) = keys (b :: bs) :=
        sorted_keys_ext hx hy (fun k => (hp.map Prod.fst).mem_iff)
      have hk : a.1 = b.1 := (List.cons.inj (show a.1 :: keys as = b.1 :: keys bs from he)).1
      have hab : a = b := by
        rcases List.mem_cons.mp hmem with he | htail
        · exact he
        · exact False.elim (head_not_mem_keys hy (by simpa [hk] using keyOfMem htail))
      subst b
      exact congrArg (List.cons a)
        (ih (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2 (List.Perm.cons_inv hp))

theorem keyed_zip_exact {xs ys : List (Entry V)}
    (hx : xs.Pairwise Before) (hy : ys.Pairwise Before) (hk : keys xs = keys ys)
    (a b : Entry V) :
    (a, b) ∈ xs.zip ys ↔ a ∈ xs ∧ b ∈ ys ∧ a.1 = b.1 := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      have ⟨hh, ht⟩ := List.cons.inj (show x.1 :: keys xs = y.1 :: keys ys from hk)
      have ih' := ih (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2 ht
      have hnX := head_not_mem_keys hx
      have hnY := head_not_mem_keys hy
      change (a, b) ∈ (x, y) :: xs.zip ys ↔
        a ∈ x :: xs ∧ b ∈ y :: ys ∧ a.1 = b.1
      constructor
      · intro hm
        rcases List.mem_cons.mp hm with hm | hm
        · have ⟨ha,hb⟩ := Prod.mk.inj hm
          subst a
          subst b
          exact ⟨by simp, by simp, hh⟩
        · obtain ⟨ha,hb,hkey⟩ := ih'.mp hm
          exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hkey⟩
      · rintro ⟨ha,hb,hkey⟩
        rcases List.mem_cons.mp ha with rfl | ha <;>
          rcases List.mem_cons.mp hb with rfl | hb
        · exact List.mem_cons_self ..
        · exact False.elim (hnY (by simpa [← hh, hkey] using keyOfMem hb))
        · exact False.elim (hnX (by simpa [hh, ← hkey] using keyOfMem ha))
        · exact List.mem_cons_of_mem _ (ih'.mpr ⟨ha,hb,hkey⟩)

theorem align_complete {left right xs ys : List (Entry V)}
    (pl : left.Perm xs) (pr : right.Perm ys)
    (hx : xs.Pairwise Before) (hy : ys.Pairwise Before) :
    (align xs ys = none ↔ ¬ SameKeys left right) ∧
      ∀ zs, align xs ys = some zs →
        zs = values xs ys ∧
        (∀ a b, (a,b) ∈ xs.zip ys ↔ a ∈ left ∧ b ∈ right ∧ a.1 = b.1) ∧
        (xs.zip ys).map Prod.fst = xs ∧ (xs.zip ys).map Prod.snd = ys ∧
        (xs.zip ys).Pairwise (fun a b => Before a.1 b.1) := by
  have hs : SameKeys xs ys ↔ SameKeys left right := by
    constructor <;> intro h k
    · exact (pl.map Prod.fst).mem_iff.trans ((h k).trans (pr.map Prod.fst).mem_iff.symm)
    · exact (pl.map Prod.fst).mem_iff.symm.trans ((h k).trans (pr.map Prod.fst).mem_iff)
  refine ⟨(sorted_align_none hx hy).trans (not_congr hs), ?_⟩
  intro zs hz
  have hk : keys xs = keys ys := by
    by_cases h : keys xs = keys ys
    · exact h
    · simp [align_exact, h] at hz
  have hv : zs = values xs ys := by simpa [align_exact, hk, eq_comm] using hz
  have hl : xs.length = ys.length := by simpa [keys] using congrArg List.length hk
  have hf := List.map_fst_zip (Nat.le_of_eq hl)
  have hr := List.map_snd_zip (Nat.le_of_eq hl.symm)
  refine ⟨hv, ?_, hf, hr, List.pairwise_map.mp (hf.symm ▸ hx)⟩
  intro a b
  rw [keyed_zip_exact hx hy hk]
  exact and_congr pl.mem_iff.symm (and_congr pr.mem_iff.symm Iff.rfl)

theorem align_order_independent {l₁ l₂ r₁ r₂ x₁ x₂ y₁ y₂ : List (Entry V)}
    (lp : l₁.Perm l₂) (rp : r₁.Perm r₂)
    (lx₁ : l₁.Perm x₁) (lx₂ : l₂.Perm x₂)
    (ry₁ : r₁.Perm y₁) (ry₂ : r₂.Perm y₂)
    (hx₁ : x₁.Pairwise Before) (hx₂ : x₂.Pairwise Before)
    (hy₁ : y₁.Pairwise Before) (hy₂ : y₂.Pairwise Before) :
    align x₁ y₁ = align x₂ y₂ := by
  rw [sorted_perm_unique hx₁ hx₂ (lx₁.symm.trans (lp.trans lx₂)),
      sorted_perm_unique hy₁ hy₂ (ry₁.symm.trans (rp.trans ry₂))]

theorem unequal_lengths {xs ys : List (Entry V)} (h : xs.length ≠ ys.length) :
    align xs ys = none := by simp [align, h]

theorem first_key_mismatch {a b : Entry V} {xs ys : List (Entry V)}
    (h : a.1 ≠ b.1) : scan (a :: xs) (b :: ys) = none := by simp [scan, h]

theorem strict_of_nondecreasing_unique {xs : List (Entry V)}
    (hs : xs.Pairwise Nondecreasing) (hu : (keys xs).Nodup) :
    xs.Pairwise Before := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have ⟨hn, ht⟩ := List.nodup_cons.mp (show (x.1 :: keys xs).Nodup from hu)
    refine List.pairwise_cons.mpr ⟨?_, ih htail ht⟩
    intro y hy
    exact Std.lt_of_le_of_ne (hhead y hy) (fun h => hn (h ▸ keyOfMem hy))

theorem sorted_result_is_strict {source sorted : List (Entry V)}
    (hu : (keys source).Nodup) (p : source.Perm sorted)
    (hs : sorted.Pairwise Nondecreasing) : sorted.Pairwise Before :=
  strict_of_nondecreasing_unique hs ((p.map Prod.fst).nodup_iff.mp hu)

theorem match_from_sorted_perms {left right xs ys : List (Entry V)}
    (ul : (keys left).Nodup) (ur : (keys right).Nodup)
    (pl : left.Perm xs) (pr : right.Perm ys)
    (sx : xs.Pairwise Nondecreasing) (sy : ys.Pairwise Nondecreasing) :
    (align xs ys = none ↔ ¬ SameKeys left right) ∧
      ∀ zs, align xs ys = some zs →
        zs = values xs ys ∧
        (∀ a b, (a,b) ∈ xs.zip ys ↔ a ∈ left ∧ b ∈ right ∧ a.1 = b.1) ∧
        (xs.zip ys).map Prod.fst = xs ∧ (xs.zip ys).map Prod.snd = ys ∧
        (xs.zip ys).Pairwise (fun a b => Before a.1 b.1) :=
  align_complete pl pr (sorted_result_is_strict ul pl sx) (sorted_result_is_strict ur pr sy)

theorem encoded_keys (xs : List (NameEntry V)) :
    keys (encodeEntries xs) = (xs.map Prod.fst).map bytes := by
  simp [keys, encodeEntries, encodeEntry, List.map_map, Function.comp_def]

def SameNameKeys (left right : List (NameEntry V)) : Prop :=
  ∀ s : String, s ∈ left.map Prod.fst ↔ s ∈ right.map Prod.fst

theorem same_name_keys_iff (left right : List (NameEntry V)) :
    SameKeys (encodeEntries left) (encodeEntries right) ↔ SameNameKeys left right := by
  have injective_mem (s : String) (cs : List String) :
      bytes s ∈ cs.map bytes ↔ s ∈ cs := by
    constructor
    · intro h
      obtain ⟨t, ht, he⟩ := List.mem_map.mp h
      exact (byte_equal_iff t s).mp he ▸ ht
    · exact List.mem_map_of_mem
  constructor
  · intro h s
    have hs := h (bytes s)
    rw [encoded_keys, encoded_keys, injective_mem, injective_mem] at hs
    exact hs
  · intro h k
    rw [encoded_keys, encoded_keys]
    constructor
    · intro hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
      exact List.mem_map_of_mem ((h s).mp hs)
    · intro hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      exact List.mem_map_of_mem ((h s).mpr hs)

theorem matching_names_none {left right : List (NameEntry V)} {xs ys : List (Entry V)}
    (ul : (left.map Prod.fst).Nodup) (ur : (right.map Prod.fst).Nodup)
    (pl : (encodeEntries left).Perm xs) (pr : (encodeEntries right).Perm ys)
    (sx : xs.Pairwise Nondecreasing) (sy : ys.Pairwise Nondecreasing) :
    align xs ys = none ↔ ¬ SameNameKeys left right :=
  (match_from_sorted_perms (encoded_nodup ul) (encoded_nodup ur) pl pr sx sy).1.trans
    (not_congr (same_name_keys_iff left right))

theorem mismatch_precedes_value_pairs (a b : NameEntry V) (xs ys : List (Entry V))
    (h : a.1 ≠ b.1) : scan (encodeEntry a :: xs) (encodeEntry b :: ys) = none := by
  have hbytes : bytes a.1 ≠ bytes b.1 := fun he => h ((byte_equal_iff _ _).mp he)
  simp [scan, encodeEntry, hbytes]

theorem matching_names_iff {left right : List (NameEntry V)} {xs ys : List (Entry V)}
    (ul : (left.map Prod.fst).Nodup) (ur : (right.map Prod.fst).Nodup)
    (pl : (encodeEntries left).Perm xs) (pr : (encodeEntries right).Perm ys)
    (sx : xs.Pairwise Nondecreasing) (sy : ys.Pairwise Nondecreasing)
    {zs} (ok : align xs ys = some zs) (a b : NameEntry V) :
    (encodeEntry a, encodeEntry b) ∈ xs.zip ys ↔ a ∈ left ∧ b ∈ right ∧ a.1 = b.1 := by
  have h := ((match_from_sorted_perms (encoded_nodup ul) (encoded_nodup ur) pl pr sx sy).2 zs ok).2.1
  exact (h (encodeEntry a) (encodeEntry b)).trans
    (and_congr (encode_mem_iff a left)
      (and_congr (encode_mem_iff b right) (byte_equal_iff a.1 b.1)))

theorem matching_names_order_independent {l₁ l₂ r₁ r₂ : List (NameEntry V)}
    {x₁ x₂ y₁ y₂ : List (Entry V)}
    (lp : l₁.Perm l₂) (rp : r₁.Perm r₂)
    (ul : (l₁.map Prod.fst).Nodup) (ur : (r₁.map Prod.fst).Nodup)
    (px₁ : (encodeEntries l₁).Perm x₁) (px₂ : (encodeEntries l₂).Perm x₂)
    (py₁ : (encodeEntries r₁).Perm y₁) (py₂ : (encodeEntries r₂).Perm y₂)
    (hx₁ : x₁.Pairwise Nondecreasing) (hx₂ : x₂.Pairwise Nondecreasing)
    (hy₁ : y₁.Pairwise Nondecreasing) (hy₂ : y₂.Pairwise Nondecreasing) :
    align x₁ y₁ = align x₂ y₂ :=
  align_order_independent (lp.map encodeEntry) (rp.map encodeEntry) px₁ px₂ py₁ py₂
    (sorted_result_is_strict (encoded_nodup ul) px₁ hx₁)
    (sorted_result_is_strict (encoded_nodup ul) ((lp.map encodeEntry).trans px₂) hx₂)
    (sorted_result_is_strict (encoded_nodup ur) py₁ hy₁)
    (sorted_result_is_strict (encoded_nodup ur) ((rp.map encodeEntry).trans py₂) hy₂)

#print axioms byte_compare_eq_scalar
#print axioms byte_equal_iff
#print axioms matching_names_none
#print axioms matching_names_iff
#print axioms matching_names_order_independent
#print axioms align_complete
#print axioms align_order_independent

end Feelite.ContextKeys
