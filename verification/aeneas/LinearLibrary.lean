import Aeneas

open Aeneas Aeneas.Std

namespace Feelite.LinearLibrary

structure RangeCloned (clone : core.ops.range.Range Usize → Result (core.ops.range.Range Usize)) :
    Prop where
  result (range : core.ops.range.Range Usize) : clone range = .ok range

structure ResultUnitCloned
    (clone : core.result.Result Unit E → Result (core.result.Result Unit E))
    (cloneError : E → Result E) : Prop where
  success : clone (.Ok ()) = .ok (.Ok ())
  failure (error : E) : clone (.Err error) = (do
    let copy ← cloneError error
    .ok (.Err copy))

end Feelite.LinearLibrary
