import DecimalTextRenderingFinalStatementTypes
import DecimalTextRenderingDomain
import PublicClassificationProof
import NumberStorageProof

namespace Feelite.DecimalTextRenderingProof

open Aeneas Aeneas.Std RestatementView
open PublicClassificationSpec (coefficientValue)
open PublicClassificationSpecIndependent (Decimal signedValue Publishable Allowed allowed_publishable)
open DecimalTextRenderingDigits DecimalTextRenderingDomain DecimalTextRenderingHost DecimalTextRenderingMath DecimalTextRenderingPremises DecimalTextRenderingSpec DecimalTextRenderingFinalStatementTypes
open feelite.number (Number)

private theorem render_codes (c : Contracts) (d : Decimal) (hp : Publishable (signedValue d)) :
    ∃ codes, Plain (signedValue d) codes ∧ Writes feelite.number.decimal_text.render_public d codes := by
  by_cases hz : coefficientValue d.coefficient = 0
  · exact ⟨[48], Or.inl ⟨signed_zero hz, rfl⟩, c.renderHolds.zero d hz⟩
  · obtain ⟨hs, hp'⟩ := public_placement hz hp
    exact ⟨_, hp', c.renderHolds.nonzero d _ hz (writer_frame c.writerHolds hz) hs⟩

private theorem rendered (c : Contracts) (n : Number) (reads : ¬ IsNarrow n → WideReads)
    (hp : Publishable (signedValue (RestatementView.stored n).1))
    (hd : (RestatementView.stored n).2 = .Ok ()) :
    ∃ codes, Plain (signedValue (RestatementView.stored n).1) codes ∧
      Number.to_decimal_text n = .ok (.Ok (String.ofList (codes.map Char.ofNat))) := by
  obtain ⟨codes, h, out, hr, hw⟩ := render_codes c (RestatementView.stored n).1 hp
  exact ⟨codes, h,
    public_success c.utfHolds c.ownedHolds n out codes reads hd hr hw (plain_ascii h)⟩

theorem stored_holds : DecimalTextRenderingFinalStatementTypes.stored := by
  intro c n reads
  change Allowed (signedValue (RestatementView.stored n).1) (RestatementView.stored n).2 → _
  intro allowed
  cases hd : (RestatementView.stored n).2 with
  | Err err =>
    rw [hd] at allowed
    exact ⟨_, public_failure n err reads hd, allowed⟩
  | Ok u =>
    cases u
    rw [hd] at allowed
    obtain ⟨codes, h, result⟩ := rendered c n reads allowed hd
    exact ⟨_, result, allowed, codes, h, (plain_length allowed h).2, rfl⟩

private theorem output_reads {d : Decimal} {classification : RestatementView.Classification}
    {n : Number} (same : n = encode (d, classification))
    (content : ¬ SelectsNarrow d → StoreValue ∧ WideReads) :
    ¬ IsNarrow n → WideReads := by
  intro wide
  apply (content ?_).2
  intro narrow
  apply wide
  rw [same]
  simp only [encode, narrow, ite_true, IsNarrow]

theorem full_of_from_exact (build : NumberStorageSpec.FromExact) : full := by
  intro c exponent slots d valid content
  obtain ⟨post, returns⟩ := build (classifyNumber_holds c.domain) exponent slots d valid
    (fun wide => (content wide).1)
  refine ⟨?_, returns⟩
  intro pair hp
  rcases pair with ⟨n, out⟩
  obtain ⟨classification, same, outValid, _, allowed⟩ := post (n, out) hp
  have fields : RestatementView.stored n = (d, classification) := by
    change n = encode (d, classification) at same
    rw [same, NumberStorageProof.encoded_fields exponent]
  have domain := (allowedResult_iff_signedValue d classification).mp allowed
  have print := stored_holds c n (output_reads same content)
  have allowedStored : Allowed (signedValue (RestatementView.stored n).1)
      (RestatementView.stored n).2 := by rw [fields]; exact domain
  obtain ⟨result, run, output⟩ := print allowedStored
  refine ⟨outValid, classification, same, result, ?_⟩
  rw [fields] at output
  simp only [Printed, fields]
  exact ⟨trivial, domain, run, output⟩

theorem byte_exact_of_from_exact (build : NumberStorageSpec.FromExact) : byteExact := by
  intro c exponent slots d valid isPublic content
  obtain ⟨post, returns⟩ := build (classifyNumber_holds c.domain) exponent slots d valid
    (fun wide => (content wide).1)
  refine ⟨?_, fun h => returns ?_⟩
  · intro pair hp
    rcases pair with ⟨n, out⟩
    obtain ⟨classification, same, outValid, _, allowed⟩ := post (n, out) hp
    have classified := allowed_publishable _ _ isPublic
      ((allowedResult_iff_signedValue d classification).mp allowed)
    subst classification
    have fields : RestatementView.stored n = (d, .Ok ()) := by
      change n = encode (d, .Ok ()) at same
      rw [same, NumberStorageProof.encoded_fields exponent]
    have outPublic : Publishable (signedValue (RestatementView.stored n).1) := by
      rw [fields]
      exact isPublic
    have outDomain : (RestatementView.stored n).2 = .Ok () := by rw [fields]
    obtain ⟨codes, plain, run⟩ := rendered c n (output_reads same content) outPublic outDomain
    rw [fields] at plain
    obtain ⟨low, high⟩ := plain_length isPublic plain
    exact ⟨outValid, same, _, run, codes, plain, low, high, plain_utf8 plain, plain_utf8_size plain, rfl⟩
  · rcases h with narrow | wide
    · exact Or.inl narrow
    · right
      obtain ⟨classification, allowed, run⟩ := classifyNumber_holds c.domain d.coefficient d.exponent
      have classified := allowed_publishable _ _ isPublic
        ((allowedResult_iff_signedValue d classification).mp allowed)
      exact ⟨.Ok (), classified ▸ run, wide⟩

theorem full_holds : full :=
  full_of_from_exact NumberStorageProof.from_exact

theorem byteExact_holds : byteExact :=
  byte_exact_of_from_exact NumberStorageProof.from_exact

theorem representation_holds : representation := by
  intro contracts exponent slotsA slotsB a b validA validB publicA equal
  have publicB : Publishable (signedValue b) := equal ▸ publicA
  refine ⟨?_, ?_, ?_⟩
  · intro content ra rb runA runB
    have left := byteExact_holds contracts exponent slotsA a validA publicA
      (fun h => content (fun both => h both.1))
    have right := byteExact_holds contracts exponent slotsB b validB publicB
      (fun h => content (fun both => h both.2))
    change Std.bind (Number.from_exact slotsA a) (fun (n, _) => Number.to_decimal_text n) = .ok ra at runA
    change Std.bind (Number.from_exact slotsB b) (fun (n, _) => Number.to_decimal_text n) = .ok rb at runB
    obtain ⟨na, storedA, printA⟩ := NumberStorageProof.bind_returned runA
    obtain ⟨nb, storedB, printB⟩ := NumberStorageProof.bind_returned runB
    obtain ⟨_, _, outA, ha, codesA, plainA, _, _, _, _, textA⟩ := left.1 na storedA
    obtain ⟨_, _, outB, hb, codesB, plainB, _, _, _, _, textB⟩ := right.1 nb storedB
    have eqA : ra = outA := Result.ok_injective (printA.symm.trans ha)
    have eqB : rb = outB := Result.ok_injective (printB.symm.trans hb)
    rw [equal] at plainA
    rw [eqA, eqB, textA, textB, plain_unique plainA plainB]
  · intro content returns
    have output := byteExact_holds contracts exponent slotsA a validA publicA content
    obtain ⟨⟨n, out⟩, run⟩ := output.2 returns
    obtain ⟨_, _, r, rendered, _⟩ := output.1 (n, out) run
    exact ⟨r, by simp only [bind_tc_eq, run, Std.bind_ok, rendered]⟩
  · intro content returns
    have output := byteExact_holds contracts exponent slotsB b validB publicB content
    obtain ⟨⟨n, out⟩, run⟩ := output.2 returns
    obtain ⟨_, _, r, rendered, _⟩ := output.1 (n, out) run
    exact ⟨r, by simp only [bind_tc_eq, run, Std.bind_ok, rendered]⟩

#print axioms stored_holds
#print axioms full_holds
#print axioms byteExact_holds
#print axioms representation_holds
#print axioms DecimalTextRenderingPremises.premisesJointlySatisfiable

end Feelite.DecimalTextRenderingProof
