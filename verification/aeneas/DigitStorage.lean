import BoundaryStore
import DecimalClassificationProved

namespace Feelite.BoundaryCommon

theorem store_of_digits : Storage DecimalClassificationProved.Calls :=
  store_of_classification DecimalClassificationProved.Calls.contracts

end Feelite.BoundaryCommon

#print axioms Feelite.BoundaryCommon.store_of_digits
