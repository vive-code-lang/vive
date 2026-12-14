-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Copy.Rows

namespace Vive.Core.Reference.Library.PackedKey.Copy
open Adapter

def Phase.stage : Phase → Stage
  | .refuse | .head ..=>.enter | .plan _=>.plan | .setup _=>.setup | .each ..=>.each | .tail _=>.finish

theorem stage (r : Given k) : r.val.stage=k.out.stage := by
  rw [pick r,route]
  cases r.val.stage
  · by_cases h : r.val.x.valid <;>simp [h,Phase.stage]
  all_goals rfl

theorem prefix_ (r : Given k) (h : k.out=.head short true) :
    r.val.x.valid ∧ r.val.x.short=short ∧ 0<r.val.x.head := by
  have at_ : r.val.stage=.enter := by rw [stage r,h];rfl
  simp only [pick r,route,at_] at h
  split at h
  · have pp:=Phase.head.inj h
    exact ⟨by assumption,pp.1,of_decide_eq_true pp.2⟩
  · contradiction

theorem suffix (r : Given k) (h : k.out=.tail true) :
    r.val.x.valid ∧ r.val.j=r.val.x.groups ∧ 0<r.val.x.tail := by
  have at_ : r.val.stage=.finish := by rw [stage r,h];rfl
  simp only [pick r,route,at_,Phase.tail.injEq] at h
  exact ⟨r.val.valid (by simp [at_]),r.val.last at_,of_decide_eq_true h⟩

theorem setup_ (r : Given k) (h : k.out=.setup true) :
    r.val.x.valid ∧ r.val.j=0 ∧ 0<r.val.x.groups := by
  have at_ : r.val.stage=.setup := by rw [stage r,h];rfl
  simp only [pick r,route,at_,Phase.setup.injEq] at h
  exact ⟨r.val.valid (by simp [at_]),r.val.early (by simp [at_]) (by simp [at_]),(of_decide_eq_true h).2⟩

theorem inside (r : Given k) (h : k.out=.each shifted_ true) :
    r.val.x.valid ∧ r.val.j<r.val.x.groups ∧ decide (r.val.x.amount≠0)=shifted_ := by
  have at_ : r.val.stage=.each := by rw [stage r,h];rfl
  simp only [pick r,route,at_,Phase.each.injEq] at h
  have lt:=of_decide_eq_true h.2
  refine ⟨r.val.valid (by simp [at_]),lt,?_⟩
  simpa [Input.shifted,show 0<r.val.x.groups by omega] using h.1

theorem moving (c : Cursor) (nz : c.x.amount≠0) : eval c merged=c.x.middle c.j := by
  rw [c.x.moved,if_neg nz]
  have small:=c.x.width
  have sub : 64-(Endian.bits c.x.amount).toUInt64=(Endian.bits (8-c.x.amount)).toUInt64 := by
    have le : Endian.bits c.x.amount≤64 := by unfold Endian.bits;omega
    rw [show Endian.bits (8-c.x.amount)=64-Endian.bits c.x.amount by unfold Endian.bits;omega]
    exact (UInt64.ofNat_sub le).symm
  change (c.x.left c.j <<< ((Endian.bits c.x.amount).toUInt64 % 64)) |||
    (c.x.left (c.j+1) >>> ((64-(Endian.bits c.x.amount).toUInt64) % 64))=_
  rw [sub,Blend.small small,Blend.small (by omega)];rfl
end Vive.Core.Reference.Library.PackedKey.Copy
