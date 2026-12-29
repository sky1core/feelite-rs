import NormalizeReference.NumberDomainProbe

namespace Feelite.NormalizeLinkEquality

open Aeneas Aeneas.Std

theorem normalize :
    @feelite.feelite_decnum.fixed_exact.normalized.normalize.extracted =
      @_root_.feelite_decnum.fixed_exact.normalized.normalize := by
  funext C inst coefficient exponent negative
  simp only [feelite.feelite_decnum.fixed_exact.normalized.normalize.extracted,
    feelite_decnum.fixed_exact.normalized.normalize, Std.lift, Std.bind_ok]
  congr 1
  funext zero
  split
  · unfold feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal.ZERO
    rfl
  · split
    · congr 1
      funext offset
      congr 1
      funext cast
      congr 1
      funext converted
      congr 1
      funext flow
      cases flow with
      | Continue _ =>
        simp [Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair]
        rfl
      | Break _ =>
        simp [Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair]
    · rfl

#print axioms normalize

end Feelite.NormalizeLinkEquality
