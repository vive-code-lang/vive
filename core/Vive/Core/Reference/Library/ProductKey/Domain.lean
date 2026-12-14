-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ProductKey.Model
import Vive.Core.Reference.Library.ProductKey.Scalar
import Vive.Core.Reference.Library.ProductKey.Integer.Equal

/-! The structural hash visits each word once and visits the length of an
    owner before its contents. This stream identifies each field even
    when several variable-length owners are adjacent. -/
namespace Vive.Core.Reference.Library.ProductKey

structure Domain where
  Key : Type
  [dec : DecidableEq Key]
  [inh : Inhabited Key]
  [content : ContentKey Key]
  [ops : ContentKey.Operations Key]
  zero : ContentKey.units (default : Key) = 0
  stream : Key → List UInt64
  folded : ∀ k s, ContentKey.fold k s = (stream k).foldl Digest.update s
  unique : ∀ a b u v, stream a ++ u = stream b ++ v ↔ ContentKey.same a b ∧ u=v

attribute [instance] Domain.inh Domain.dec Domain.content Domain.ops

def scalar : Domain where
  Key := Scalar
  stream x := [x.n]
  zero := rfl
  folded _ _ := rfl
  unique a b _ _ := by
    change _ ↔ decide ([a.n]=[b.n])=true ∧ _
    simp

def owner : Domain where
  Key := OwnerKey.Key
  inh := ⟨⟨0,#[],by decide⟩⟩
  stream x := x.cells.size.toUInt64 :: x.cells.toList
  zero := rfl
  folded _ _ := rfl
  unique a b u v := by
    change _ ↔ decide (a.cells.toList=b.cells.toList)=true ∧ _
    simp only [List.cons_append,List.cons.injEq,decide_eq_true_eq]
    constructor
    · rintro ⟨size,rows⟩
      have eq := congrArg UInt64.toNat size
      rw [UInt64.toNat_ofNat_of_lt' a.fits,UInt64.toNat_ofNat_of_lt' b.fits] at eq
      exact List.append_inj rows (by simpa using eq)
    · rintro ⟨same,rfl⟩
      have eq : a.cells.size=b.cells.size := by simpa using congrArg List.length same
      simp [eq,same]

def integer (d : IntDomain) : Domain where
  Key := Integer d
  stream x := [x.bits]
  zero := rfl
  folded _ _ := rfl
  unique a b _ _ := by
    change _ ↔ decide ([a.bits]=[b.bits])=true ∧ _
    simp

end Vive.Core.Reference.Library.ProductKey
