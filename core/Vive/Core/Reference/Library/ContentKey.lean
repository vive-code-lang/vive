-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerKey.Equal

/-! Content equality leaves allocation identity with the physical resident.
    The sequence characterizes equality. The fold may also encode lengths. -/
namespace Vive.Core.Reference.Library
class ContentKey (K : Type) where
  stored : K → Value
  contents : K → List UInt64
  units : K → Nat
  fold : K → UInt64 → UInt64
  agree : ∀ {x y}, contents x=contents y → ∀ s, fold x s=fold y s

namespace ContentKey
variable [ContentKey K]
def view (k : K) := Value.reference (stored k)
def digest (k : K) := Vive.Collections.mixKey (fold k Digest.seed)
def same (a b : K) := decide (contents a=contents b)
theorem same_of_match {a b k : K} (f : same a k) (g : same b k) : same a b :=
  decide_eq_true ((of_decide_eq_true f).trans (of_decide_eq_true g).symm)
theorem same_congruent {a b k : K} (h : same a b) : same a k=same b k := by
  unfold same at *
  rw [of_decide_eq_true h]
theorem same_hash {a b : K} (h : same a b) : digest a=digest b :=
  congrArg Vive.Collections.mixKey (agree (of_decide_eq_true h) Digest.seed)

instance : ContentKey OwnerKey.Key where
  stored := OwnerKey.Key.owner
  contents := (·.cells.toList)
  units := (·.cells.size)
  fold := OwnerKey.Key.fold
  agree {x y} h s := by
    have n : x.cells.size=y.cells.size := by simpa using congrArg List.length h
    simp only [OwnerKey.Key.fold,h,n]
end ContentKey

namespace PackedKey
structure Key where
  data : OwnerKey.Key
  size : UInt64
  deriving DecidableEq

instance : ContentKey Key where
  stored k := .record [k.data.owner,.word k.size]
  contents k := k.size :: k.data.cells.toList
  units k := k.data.cells.size
  fold k s := Digest.update (k.data.fold s) k.size
  agree {x y} h s := by
    obtain ⟨e,f⟩ := List.cons.inj h
    have g := ContentKey.agree (x:=x.data) (y:=y.data) f s
    change x.data.fold s=y.data.fold s at g
    rw [e,g]

end PackedKey
end Vive.Core.Reference.Library
