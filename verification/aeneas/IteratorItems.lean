import Aeneas

namespace Feelite.IteratorItems

open Aeneas Aeneas.Std

variable {V I : Type}

def Yields {T : Type} (input : core.iter.traits.collect.IntoIterator V T I) (iter : I) : List T → Prop
  | [] => ∃ next, input.iteratorInst.next iter = .ok (none, next)
  | x :: xs => ∃ next, input.iteratorInst.next iter = .ok (some x, next) ∧ Yields input next xs

def CloneYields {T : Type} (clone : core.clone.Clone I)
    (input : core.iter.traits.collect.IntoIterator V T I) : Prop :=
  ∀ iter xs, Yields input iter xs → ∃ copied, clone.clone iter = .ok copied ∧ Yields input copied xs

def ShortCircuit {C T : Type} (stop : Bool) (test : core.ops.function.FnMut C T Bool) :
    C → List T → Result Bool
  | _, [] => .ok (!stop)
  | c, x :: xs => do
    let (b, after) ← test.call_mut c x
    if b = stop then .ok stop else ShortCircuit stop test after xs

end Feelite.IteratorItems
