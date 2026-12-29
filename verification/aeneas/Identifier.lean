import IdentifierCall

namespace Feelite.Identifier

open Aeneas Aeneas.Std Result ControlFlow
open IdentifierCall (Operations)
open IdentifierCall.syntax.names

def letter (n : Nat) : Bool := decide (65 ≤ n ∧ n ≤ 90 ∨ 97 ≤ n ∧ n ≤ 122)
def digit (n : Nat) : Bool := decide (48 ≤ n ∧ n ≤ 57)
structure Unicode where
  xidStart : Char → Bool
  xidContinue : Char → Bool
  nfc : List Char → Bool

def between (a n b : Nat) := decide (a ≤ n ∧ n ≤ b)

def excluded (n : Nat) : Bool :=
  between 128 n 160 || decide (n = 173 ∨ n = 847 ∨ n = 1564 ∨ n = 1757 ∨ n = 1807 ∨ n = 2274) ||
  between 1536 n 1541 || between 2192 n 2193 || between 4447 n 4448 || decide (n = 5760) ||
  between 6068 n 6069 || between 6155 n 6159 || between 8192 n 8207 || between 8232 n 8239 ||
  between 8287 n 8303 || decide (n = 12288 ∨ n = 12644 ∨ n = 65279 ∨ n = 65440 ∨ n = 69821 ∨ n = 69837) ||
  between 65024 n 65039 || between 65520 n 65531 || between 78896 n 78911 ||
  between 113824 n 113827 || between 119155 n 119162 || between 917504 n 921599

def exceptions (n : Nat) : Bool :=
  decide (n = 170 ∨ n = 181 ∨ n = 186 ∨ n = 8276 ∨ n = 78913 ∨ n = 78914 ∨ n = 94180)

def nonAscii (u : Unicode) (initial : Bool) (c : Char) : Bool :=
  (if initial then u.xidStart c else u.xidContinue c) && !exceptions c.toNat && !excluded c.toNat

def allowed (u : Unicode) (initial : Bool) (c : Char) : Bool :=
  if c.toNat < 128 then
    letter c.toNat || decide (c.toNat = 95) || (!initial && digit c.toNat)
  else nonAscii u initial c

def key (u : Unicode) : List Char → Bool
  | [] => false
  | c :: cs => allowed u true c && cs.all (allowed u false) && u.nfc (c :: cs)

def encoded (cs : List Char) : List Nat :=
  cs.flatMap (fun c => (String.utf8EncodeChar c).map UInt8.toNat)

def bytes (s : Str) := s.val.map (fun b => b.val)

private abbrev rangeIndex :=
  IdentifierCall.core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr

structure Contracts (u : Unicode) (ops : Operations) : Prop where
  asciiText : ∀ s cs, bytes s = encoded cs →
    ops.asciiText s = .ok (cs.all fun c => decide (c.toNat < 128))
  asciiNfc : ∀ cs, (cs.all fun c : Char => decide (c.toNat < 128)) = true → u.nfc cs = true
  normalization : ∀ s cs, bytes s = encoded cs → ops.nfc s = .ok (u.nfc cs)
  start : ∀ c, ops.xidStart c = .ok (u.xidStart c)
  continuation : ∀ c, ops.xidContinue c = .ok (u.xidContinue c)
  asBytes : ∀ s, ops.asBytes s = .ok (show Slice U8 from s)
  length : ∀ s, ∃ len, ops.length s = .ok len ∧ len.val = (bytes s).length
  empty : ∀ s, ops.empty s = .ok (bytes s).isEmpty
  ascii : ∀ b, ops.ascii b = .ok (decide (b.val < 128))
  alpha : ∀ b, ops.alpha b = .ok (letter b.val)
  digitByte : ∀ b, ops.digit b = .ok (digit b.val)
  suffix : ∀ (s : Str) (n : Usize) cs, n.val ≤ (bytes s).length →
    (bytes s).drop n.val = encoded cs →
    ∃ t, ops.suffix (rangeIndex ops) s ⟨n⟩ = .ok t ∧ bytes t = encoded cs
  next : ∀ t c cs, bytes t = encoded (c :: cs) →
    ∃ it, ops.next ⟨⟨t, 0⟩⟩ = .ok (some c, it)
  code : ∀ c, ∃ v, ops.code c = .ok v ∧ v.val = c.toNat
  width : ∀ c, ∃ n, ops.width c = .ok n ∧ n.val = c.utf8Size

variable {u : Unicode} {ops : Operations}

private theorem interval (a n b : U32) :
    (if a ≤ n then if n ≤ b then ok true else ok false else ok false) =
      .ok (between a.val n.val b.val) := by
  simp only [between, UScalar.le_equiv]
  split <;> simp [*]
  split <;> simp [*]

private theorem disjunction (p q : Bool) :
    (if p then ok true else ok q) = .ok (p || q) := by cases p <;> rfl

private theorem single (n : U32) (q : Bool) :
    (if n = 5760#u32 then ok true else ok q) = .ok (decide (n.val = 5760) || q) := by
  have mark : (n = 5760#u32) = (n.val = 5760) := propext (UScalar.eq_equiv ..)
  simp only [mark]
  split <;> simp [*]

private def lowerPointsTest (n : U32) : Result Bool :=
  match n with
  | 173#uscalar => ok true
  | 847#uscalar => ok true
  | 1564#uscalar => ok true
  | 1757#uscalar => ok true
  | 1807#uscalar => ok true
  | 2274#uscalar => ok true
  | _ => ok false

private theorem lowerPoints (n : U32) :
    lowerPointsTest n =
    .ok (decide (n.val = 173 ∨ n.val = 847 ∨ n.val = 1564 ∨ n.val = 1757 ∨ n.val = 1807 ∨ n.val = 2274)) := by
  unfold lowerPointsTest
  split <;> try rfl
  simp
  rename_i p1 p2 p3 p4 p5 p6
  exact ⟨fun e => p1 (UScalar.eq_of_val_eq e),
    fun e => p2 (UScalar.eq_of_val_eq e),
    fun e => p3 (UScalar.eq_of_val_eq e),
    fun e => p4 (UScalar.eq_of_val_eq e),
    fun e => p5 (UScalar.eq_of_val_eq e),
    fun e => p6 (UScalar.eq_of_val_eq e)⟩

private def upperPointsTest (n : U32) : Result Bool :=
  match n with
  | 12288#uscalar => ok true
  | 12644#uscalar => ok true
  | 65279#uscalar => ok true
  | 65440#uscalar => ok true
  | 69821#uscalar => ok true
  | 69837#uscalar => ok true
  | _ => ok false

private theorem upperPoints (n : U32) :
    upperPointsTest n =
    .ok (decide (n.val = 12288 ∨ n.val = 12644 ∨ n.val = 65279 ∨ n.val = 65440 ∨ n.val = 69821 ∨ n.val = 69837)) := by
  unfold upperPointsTest
  split <;> try rfl
  simp
  rename_i p1 p2 p3 p4 p5 p6
  exact ⟨fun e => p1 (UScalar.eq_of_val_eq e),
    fun e => p2 (UScalar.eq_of_val_eq e),
    fun e => p3 (UScalar.eq_of_val_eq e),
    fun e => p4 (UScalar.eq_of_val_eq e),
    fun e => p5 (UScalar.eq_of_val_eq e),
    fun e => p6 (UScalar.eq_of_val_eq e)⟩

private def extraPointsTest (n : U32) : Result Bool :=
  match n with
  | 170#uscalar => ok true
  | 181#uscalar => ok true
  | 186#uscalar => ok true
  | 8276#uscalar => ok true
  | 78913#uscalar => ok true
  | 78914#uscalar => ok true
  | 94180#uscalar => ok true
  | _ => ok false

private theorem extraPoints (n : U32) :
    extraPointsTest n =
    .ok (decide (n.val = 170 ∨ n.val = 181 ∨ n.val = 186 ∨ n.val = 8276 ∨ n.val = 78913 ∨ n.val = 78914 ∨ n.val = 94180)) := by
  unfold extraPointsTest
  split <;> try rfl
  simp
  rename_i p1 p2 p3 p4 p5 p6 p7
  exact ⟨fun e => p1 (UScalar.eq_of_val_eq e),
    fun e => p2 (UScalar.eq_of_val_eq e),
    fun e => p3 (UScalar.eq_of_val_eq e),
    fun e => p4 (UScalar.eq_of_val_eq e),
    fun e => p5 (UScalar.eq_of_val_eq e),
    fun e => p6 (UScalar.eq_of_val_eq e),
    fun e => p7 (UScalar.eq_of_val_eq e)⟩

theorem exclusions (h : Contracts u ops) (c : Char) :
    excluded_non_ascii ops c = .ok (excluded c.toNat) := by
  obtain ⟨n, call, eq⟩ := h.code c
  simp only [excluded_non_ascii, call, Std.bind_ok, interval]
  conv_lhs =>
    enter [3, 1]
    change lowerPointsTest n
    rw [lowerPoints]
  simp only [Std.bind_ok]
  conv_lhs =>
    enter [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1]
    change upperPointsTest n
    rw [upperPoints]
  simp only [Std.bind_ok, single, disjunction, excluded, Bool.or_assoc, ← eq]
  rfl

theorem name_character (h : Contracts u ops) (c : Char) (initial : Bool) :
    non_ascii_name_char ops c initial = .ok (nonAscii u initial c) := by
  obtain ⟨v, call, eq⟩ := h.code c
  have xid : (if initial then ops.xidStart c else ops.xidContinue c) =
      .ok (if initial then u.xidStart c else u.xidContinue c) := by
    cases initial <;> simp [h.start, h.continuation]
  unfold non_ascii_name_char
  simp only [xid, Std.bind_ok, call, exclusions h]
  conv_lhs =>
    enter [2, 1]
    change extraPointsTest v
    rw [extraPoints]
  simp only [Std.bind_ok, eq, nonAscii]
  rw [← exceptions.eq_def]
  cases (if initial then u.xidStart c else u.xidContinue c) <;>
    cases exceptions c.toNat <;> simp

theorem normalization (h : Contracts u ops) (s : Str) (cs : List Char)
    (valid : bytes s = encoded cs) : nfc ops s = .ok (u.nfc cs) := by
  rw [nfc, h.asciiText s cs valid, Std.bind_ok]
  split
  · rename_i ascii
    rw [h.asciiNfc cs ascii]
  · exact h.normalization s cs valid

private theorem firstByte (c : Char) (cs : List Char) :
    ∃ b, (encoded (c :: cs))[0]? = some b ∧
      (b < 128 ∨ c.toNat < 128 → b = c.toNat ∧ c.utf8Size = 1) := by
  have size := String.length_utf8EncodeChar c
  unfold encoded
  simp only [List.flatMap_cons, String.utf8EncodeChar, Char.toNat] at size ⊢
  repeat' split at size
  all_goals
    simp only [*]
    simp [UInt8.toNat_ofNat'] at size ⊢
    simp only [Char.toNat] at *
    omega

private theorem get (s : Str) (n : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) s n =
      .ok s.val[n.val]? := by
  change Result.ok ((show Slice U8 from s)[n]?) = _
  rw [Slice.getElem?_Usize_eq]

private theorem move (n w bound : Usize) (enough : n.val + w.val ≤ bound.val) :
    ∃ m : Usize, (n + w : Result Usize) = .ok m ∧ m.val = n.val + w.val := by
  have sum := UScalar.add_spec (x := n) (y := w) (by scalar_tac)
  generalize n + w = answer at sum ⊢
  cases answer with
  | ret u => exact ⟨u, rfl, (WP.spec_ok u).1 sum⟩
  | vis _ _ => simp only [WP.spec_vis] at sum
  | div => simp only [WP.spec_div] at sum

private theorem cons_length (c : Char) (cs : List Char) :
    (encoded (c :: cs)).length = c.utf8Size + (encoded cs).length := by
  simp [encoded, String.length_utf8EncodeChar]

private theorem at_byte (s : Str) (n : Usize) (c : Char) (cs : List Char)
    (suffix : (bytes s).drop n.val = encoded (c :: cs)) :
    ∃ b : U8, s.val[n.val]? = some b ∧
      (b.val < 128 ∨ c.toNat < 128 → b.val = c.toNat ∧ c.utf8Size = 1) := by
  obtain ⟨v, first, ascii⟩ := firstByte c cs
  rw [← suffix, List.getElem?_drop, Nat.add_zero, bytes, List.getElem?_map] at first
  cases atN : s.val[n.val]? with
  | none => simp [atN] at first
  | some b =>
    rw [atN, Option.map_some, Option.some.injEq] at first
    exact ⟨b, rfl, by rw [first]; exact ascii⟩

theorem step (h : Contracts u ops) (s : Str) (initial : Bool) (n : Usize) (c : Char) (cs : List Char)
    (inside : n.val ≤ (bytes s).length)
    (suffix : (bytes s).drop n.val = encoded (c :: cs)) :
    ∃ m : Usize, m.val = n.val + c.utf8Size ∧
      name_prefix_len_loop.body ops s initial n =
        .ok (if allowed u (initial && decide (n.val = 0)) c then cont m else done n) := by
  obtain ⟨b, atN, ascii⟩ := at_byte s n c cs suffix
  obtain ⟨len, _, total⟩ := h.length s
  have space := congrArg List.length suffix
  rw [List.length_drop, cons_length] at space
  unfold name_prefix_len_loop.body
  rw [h.asBytes, Std.bind_ok, get, Std.bind_ok, atN]
  have start : (n = 0#usize) = (n.val = 0) := propext (UScalar.eq_equiv ..)
  have first : (if initial then ok (decide (n = 0#usize)) else ok false) =
      .ok (initial && decide (n.val = 0)) := by cases initial <;> simp [start]
  simp only [first, h.ascii, Std.bind_ok, decide_eq_true_eq]
  by_cases one : b.val < 128
  · obtain ⟨val, width⟩ := ascii (.inl one)
    obtain ⟨m, add, size⟩ := move n 1#usize len (by change n.val + 1 ≤ _; omega)
    refine ⟨m, by rw [width]; exact size, ?_⟩
    have mark : (b = 95#u8) = (b.val = 95) := propext (UScalar.eq_equiv ..)
    simp only [ite_eq_left one, ascii_name_char, h.alpha, Std.bind_ok, allowed, ← val, mark,
      h.digitByte]
    cases a : letter b.val <;> by_cases u' : b.val = 95 <;>
      cases initial && decide (n.val = 0) <;> cases digit b.val <;>
      simp [u', add]
  · have high : 128 ≤ c.toNat := by
      by_contra! low
      have := (ascii (.inr low)).1
      omega
    obtain ⟨t, sliced, bytesT⟩ := h.suffix s n _ inside suffix
    obtain ⟨it, next⟩ := h.next t c cs bytesT
    obtain ⟨w, width, size⟩ := h.width c
    obtain ⟨m, add, newSize⟩ := move n w len (by omega)
    refine ⟨m, by omega, ?_⟩
    unfold rangeIndex at sliced
    rw [ite_eq_right one]
    simp only [sliced, Std.bind_ok, core.str.Str.chars, next, name_character h, allowed,
      ite_eq_right (Nat.not_lt.mpr high)]
    cases hh : nonAscii u (initial && decide (n.val = 0)) c <;> simp [width, add, hh]

def prefixBytes (u : Unicode) (initial : Bool) : List Char → Nat
  | [] => 0
  | c :: cs => if allowed u initial c then c.utf8Size + prefixBytes u false cs else 0

theorem scan (h : Contracts u ops) (s : Str) (initial : Bool) (cs : List Char) (n : Usize)
    (inside : n.val ≤ (bytes s).length)
    (suffix : (bytes s).drop n.val = encoded cs) :
    ∃ m : Usize, name_prefix_len_loop ops s initial n = .ok m ∧
      m.val = n.val + prefixBytes u (initial && decide (n.val = 0)) cs := by
  induction cs generalizing n with
  | nil =>
    have endPos := congrArg List.length suffix
    simp only [List.length_drop, bytes, List.length_map, encoded, List.flatMap_nil, List.length_nil] at endPos
    have atN : s.val[n.val]? = none := List.getElem?_eq_none (by omega)
    refine ⟨n, ?_, by simp [prefixBytes]⟩
    rw [name_prefix_len_loop, loop.eq_1]
    unfold name_prefix_len_loop.body
    erw [h.asBytes, Std.bind_ok, get, Std.bind_ok, atN, Std.bind_ok]
  | cons c cs ih =>
    obtain ⟨m, offset, body⟩ := step h s initial n c cs inside suffix
    rw [prefixBytes]
    unfold name_prefix_len_loop
    rw [loop.eq_1, body]
    cases good : allowed u (initial && decide (n.val = 0)) c with
    | false => exact ⟨n, by simp, rfl⟩
    | true =>
      have total := congrArg List.length suffix
      rw [List.length_drop, cons_length] at total
      have tail : (bytes s).drop m.val = encoded cs := by
        rw [offset, ← List.drop_drop, suffix, encoded, List.flatMap_cons]
        exact (show ((String.utf8EncodeChar c).map UInt8.toNat).length = c.utf8Size by
          rw [List.length_map, String.length_utf8EncodeChar]) ▸ List.drop_left
      obtain ⟨k, run, size⟩ := ih m (by omega) tail
      have past : m.val ≠ 0 := by have := c.utf8Size_pos; omega
      rw [decide_eq_false past, Bool.and_false] at size
      exact ⟨k, by simpa [name_prefix_len_loop] using run, by simp only [ite_true]; omega⟩

private theorem all_valid (u : Unicode) (initial : Bool) (cs : List Char) :
    prefixBytes u initial cs = (encoded cs).length ↔
      match cs with
      | [] => True
      | c :: rest => (allowed u initial c && rest.all (allowed u false)) = true := by
  induction cs generalizing initial with
  | nil => simp [prefixBytes, encoded]
  | cons c cs ih =>
    rw [prefixBytes, cons_length]
    cases test : allowed u initial c with
    | false =>
      have := c.utf8Size_pos
      simp [test]
      omega
    | true =>
      have rest : prefixBytes u false cs = (encoded cs).length ↔ cs.all (allowed u false) = true := by
        rw [ih]
        cases cs <;> simp
      simp [test, rest]

theorem accepts (h : Contracts u ops) (s : Str) (cs : List Char) (valid : bytes s = encoded cs) :
    identifier ops s = .ok (key u cs) := by
  obtain ⟨m, run, size⟩ := scan h s true cs 0#usize (Nat.zero_le _) valid
  obtain ⟨len, length, total⟩ := h.length s
  have exactSize : m.val = prefixBytes u true cs := by
    change m.val = 0 + prefixBytes u (true && decide (0 = 0)) cs at size
    simpa using size
  unfold identifier
  rw [h.empty, Std.bind_ok, valid]
  cases cs with
  | nil => rfl
  | cons c cs =>
    have nonempty : (encoded (c :: cs)).isEmpty = false := by
      have sz := cons_length c cs
      have := c.utf8Size_pos
      cases eq : encoded (c :: cs) with
      | nil => rw [eq, List.length_nil] at sz; omega
      | cons => rfl
    have same : m = len ↔ (allowed u true c && cs.all (allowed u false)) = true := by
      rw [UScalar.eq_equiv, exactSize, total, valid]
      exact all_valid u true (c :: cs)
    simp only [nonempty, Bool.false_eq_true, ite_false, name_prefix_len, run, Std.bind_ok,
      length, key, normalization h s (c :: cs) valid]
    by_cases ok : m = len
    · rw [ite_eq_left ok, same.mp ok, Bool.true_and]
    · have no := Bool.eq_false_iff.mpr (mt same.mpr ok)
      rw [ite_eq_right ok, no, Bool.false_and]

theorem alphabet (h : Contracts u ops) (s : Str) (cs : List Char) (valid : bytes s = encoded cs)
    (accepted : identifier ops s = .ok true) :
    ∃ c rest, cs = c :: rest ∧ u.nfc cs = true ∧ allowed u true c = true ∧
      ∀ t ∈ rest, allowed u false t = true := by
  rw [accepts h s cs valid, Result.ok.injEq] at accepted
  cases cs with
  | nil => cases accepted
  | cons c cs =>
    rw [key, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at accepted
    exact ⟨c, cs, rfl, accepted.2, accepted.1⟩

end Feelite.Identifier

#print axioms Feelite.Identifier.exclusions
#print axioms Feelite.Identifier.name_character
#print axioms Feelite.Identifier.normalization
#print axioms Feelite.Identifier.step
#print axioms Feelite.Identifier.scan
#print axioms Feelite.Identifier.accepts
#print axioms Feelite.Identifier.alphabet
