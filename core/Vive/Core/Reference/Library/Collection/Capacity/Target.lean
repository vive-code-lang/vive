-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Capacity.Choose

/-! Each request sent to the backing allocator has a representable
    logical destination. Keeping the owner and refusing preflight
    correspond to the mathematical destination as well. -/
namespace Vive.Core.Reference.Library.Collection

namespace Capacity
variable {s : Style} (r : Request s)
theorem bound (r : Request s) : r.source.cap<2^64 := by
  have b := acceptable s
  have h := r.valid.2
  unfold top at b
  omega
@[simp] theorem load (r : Request s) : r.input.store cells=(s.backing r.source.cap,r.source.items) := Input.bound ..
@[simp] theorem initial (r : Request s) : r.input.mem=r.mem := rfl
@[simp] theorem policy (r : Request s) : r.input.policy=r.policy := rfl
@[simp] theorem length (r : Request s) : index r.input count=r.source.len := by
  have h : cells.len r.input = r.source.len := by unfold Source.len; rw [load]; rfl
  unfold count; rw [Laws.atLength r.input _ (by rw [h]; exact Nat.lt_of_le_of_lt r.valid.1 (bound r)),h]
@[simp] theorem capacity (r : Request s) : index r.input (old s)=r.source.cap := by
  unfold old; split
  · exact UInt64.toNat_ofNat_of_lt' (bound r)
  · rename_i h
    change (Store.cap (r.input.store cells)).toUInt64.toNat=r.source.cap
    rw [load]; change (s.backing r.source.cap).toUInt64.toNat=_
    simp only [Style.backing,h,Bool.false_eq_true,↓reduceIte]
    exact UInt64.toNat_ofNat_of_lt' (bound r)
@[simp] theorem parameter (r : Request s) (m : Mode) : evaluate r.input m.arg = r.param m := by
  cases m with | shrink fit => cases fit <;> rfl | _ => rfl
@[simp] theorem param (r : Request s) (m : Mode) : index r.input m.arg=(r.param m).toNat := by simp [index]

def clamp (grow : Bool) (cap len n : Nat) := if grow then max cap n else min cap (max len n)
def agrees (r : Request s) (m : Mode) : Route Nat → Prop
  | .invalid => ¬ next r m ≤ s.limit
  | .keep => next r m=r.source.cap ∧ m≠.box
  | .ask n => next r m=clamp m.grow r.source.cap r.source.len n ∧ next r m≤s.limit ∧ (s.packed → n=next r m)
private theorem growth_bounds (cap n : Nat) (h : n≤top) : growth cap n ≤ top := by
  simp only [growth]; split <;> omega
private theorem vector (r : Request s) (style : s.packed=false) (e : Bool) :
    agrees r (.reserve e) (Choose.vectorPlan e r.source.cap (r.source.len+r.n.toNat)) := by
  let cap := r.source.cap
  let need := r.source.len+r.n.toNat
  have q : s.limit=top := by simp [Style.limit,style]
  have size : cap≤top := by rw [←q]; exact r.valid.2
  have dest := enough r e
  have large : need≤growth cap need := covers false false cap need
  have target : next r (.reserve e)=(if need≤cap then cap else if e then need else growth cap need) := by
    simp [next,wanted,Mode.grow,Request.param,Mode.arg?,expand,style,need,cap]
  change agrees r _ (Choose.vectorPlan e cap need)
  by_cases fit : need≤top
  · have g := growth_bounds cap need fit
    change need≤next r (.reserve e) at dest
    by_cases h : cap<need <;> cases e <;>
      simp [Choose.vectorPlan,fit,h,agrees,clamp,Mode.grow,style,q,target,show r.source.cap=cap from rfl]
    all_goals unfold top at *; split <;> omega
  · simp only [Choose.vectorPlan,fit,↓reduceIte,agrees,q]
    change need≤next r (.reserve e) at dest; omega
private theorem bytes (r : Request s) (style : s.packed=true) (e : Bool) :
    agrees r (.reserve e) (Choose.bytesPlan e r.source.cap (r.source.len+r.n.toNat)) := by
  let cap := r.source.cap
  let need := r.source.len+r.n.toNat
  let target := expand true e cap need
  have size : need≤target := covers true e cap need
  have q : s.limit=maxBytes := by simp [Style.limit,style]
  have h : next r (.reserve e)=(if need≤cap then cap else target) := by
    simp [next,wanted,Mode.grow,Request.param,Mode.arg?,style,target,cap,need]
  change agrees r _ (if cap<need then (if target ≤ maxBytes then .ask target else .invalid) else .keep)
  by_cases grow : cap<need
  · have dst : next r (.reserve e)=target := by simp [h,Nat.not_le_of_gt grow]
    by_cases ok : target≤maxBytes <;> simp [agrees,grow,ok,dst,q,clamp,Mode.grow]
    exact (Nat.max_eq_right (show cap≤target by omega)).symm
  · simp [agrees,grow,h,Nat.le_of_not_gt grow,cap] 

private theorem smaller (r : Request s) (m : Mode) (mode : m.grow=false) (pre : s.packed → m≠.box) :
    agrees r m (if s.packed then Choose.shrunk r.source.cap (max r.source.len (r.param m).toNat) else .ask (r.param m).toNat) := by
  let w := max r.source.len (r.param m).toNat
  have target : next r m=min r.source.cap w := by cases m <;> first | contradiction | rfl
  have size : r.source.cap ≤ s.limit := r.valid.2
  change agrees r m (if s.packed then Choose.shrunk r.source.cap w else .ask (r.param m).toNat)
  by_cases packed : s.packed
  · have min_ : r.source.len≤w := Nat.le_max_left ..
    by_cases lower : w<r.source.cap <;> simp [packed,Choose.shrunk,lower,agrees,clamp,mode,target,pre packed] <;> omega
  · simp [packed,agrees,clamp,mode,target,w]; omega

theorem selected (r : Request s) (m : Mode) (pre : s.packed → m≠.box) :
    agrees r m (Choose.eval r.input (Choose.route s m)) := by
  have valid : index r.input count ≤ index r.input (old s) := by simp [r.valid.1]
  have pack (h : s.packed) : index r.input (old s) ≤ maxBytes := by
    have v := r.valid.2
    simp [Style.limit,h] at v
    simpa
  cases m with
  | reserve e =>
    cases h : s.packed
    · simp only [Choose.route,h,Bool.false_eq_true,↓reduceIte,Choose.vector_eq,length,capacity,param]
      exact vector r h e
    · simp only [Choose.route,h,↓reduceIte,Choose.bytes_eq _ _ _ _ valid (pack h),length,capacity,param]
      exact bytes r h e
  | shrink fit =>
    have small := smaller r (.shrink fit) rfl pre
    cases h : s.packed
    · simpa [Choose.route,h] using small
    · simpa [Choose.route,h,Choose.shrink_eq _ _ (pack h)] using small
  | box =>
    have small := smaller r .box rfl pre
    have plain : ¬s.packed := fun v => pre v rfl
    simpa [Choose.route,plain] using small
end Capacity

end Vive.Core.Reference.Library.Collection
