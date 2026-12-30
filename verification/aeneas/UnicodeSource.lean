import Identifier
namespace Feelite.Identifier

theorem toUTF8_data_eq_encoded (s : String) :
    s.toUTF8.data.toList.map UInt8.toNat = encoded s.toList := by
  rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList]
  simp only [List.utf8Encode, List.toList_data_toByteArray, List.map_flatMap, encoded]

theorem toUTF8_comparison_source (x op y : String) :
    (x ++ op ++ y).toUTF8.data.toList.map UInt8.toNat =
      encoded x.toList ++ encoded op.toList ++ encoded y.toList := by
  simp only [toUTF8_data_eq_encoded, String.toList_append, encoded,
    List.flatMap_append, List.append_assoc]

end Feelite.Identifier
