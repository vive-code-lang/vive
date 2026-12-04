-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Within.Range
import Vive.Core.Reference.Library.Collection.Cloning.Within.Slot

/-! Extension preserves its original source even when some
    clones have already been appended to the same backing. -/
namespace Vive.Core.Reference.Library.Collection

namespace Cloning
namespace Within

namespace Request
variable (r : Request) (ys : List Value)
def at_ := r.lo+ys.length
def progress := {r.begin_ with dest:=r.data.items++ys.toArray,pos:=(r.at_ ys).toUInt64}
theorem zero : r.progress []=r.begin_ := by simp [progress,begin_,at_]
theorem original_ (v : r.inRange) (k : ys.length≤r.width) :
    original (r.progress ys)=r.chosen[ys.length]? := by
  have fits : r.at_ ys<2^64 := by have f : r.hi<2^64 := r.high.toNat_lt; unfold at_ width inRange at *;omega
  have index_ : (r.progress ys).pos.toNat=r.at_ ys := UInt64.toNat_ofNat_of_lt' fits
  have count : r.chosen.size=r.width := by simp [chosen,width,Nat.min_eq_left v.2,Nat.min_eq_right v.2]
  have pos : (r.progress ys).pos<(r.progress ys).total ↔ ys.length<r.width := by
    rw [UInt64.lt_iff_toNat_lt,index_]
    change r.lo+ys.length<r.hi ↔ ys.length<r.hi-r.lo;omega
  unfold original; simp only [pos,index_]
  by_cases e : ys.length<r.width
  · have src : r.lo+ys.length<r.data.items.size := by have := v.2; unfold width len at *;omega
    have dst : ys.length<r.chosen.size := by rw [count];exact e
    rw [if_pos e,getElem?_pos r.chosen ys.length dst]
    simp [progress,at_,chosen,Array.getElem?_append,src]
  · have dst : ¬ys.length<r.chosen.size := by rw [count]; exact e
    simp [e,Nat.le_of_not_gt dst]
theorem arrived (x : Value) : ((r.progress ys).given x).arrived.token=(r.progress (ys++[x])).token := by
  simp [progress,Builder.given,Builder.arrived,Builder.vector,Builder.token,at_,Array.append_push,←Nat.add_assoc]
theorem canPut (h : r.grant.ok) (x : Value) (k : ys.length<r.width) :
    let b := (r.progress ys).given x
    append_ b=call b #[some b.token,some x] (some #[some (r.progress (ys++[x])).token,none]) := by
  let b := (r.progress ys).given x
  have a := (r.accepted h).1
  have v : r.lo+ys.length<r.hi := by unfold width at k; omega
  have fits : r.lo+ys.length<2^64 := Nat.lt_trans v r.high.toNat_lt
  have active : b.pos<b.total := by
    rw [UInt64.lt_iff_toNat_lt]
    change (r.lo+ys.length).toUInt64.toNat < r.hi
    rw [UInt64.toNat_ofNat_of_lt' fits];exact v
  have capacity : b.dest.size<b.cap := by
    have room := r.full h
    change (r.data.items++ys.toArray).size<r.grant.cap
    unfold len at room
    simp only [Array.size_append,List.size_toArray];omega
  change append_ b=_
  rw [append_,if_pos ⟨active,capacity⟩,arrived]
  rfl
theorem done (h : r.inRange) (k : ys.length≤r.width) :
    (r.progress ys).pos=(r.progress ys).total ↔ ys.length=r.width := by
  have fits : r.at_ ys<2^64 := by have f : r.hi<2^64 := r.high.toNat_lt; unfold at_ width inRange at *; omega
  rw [←UInt64.toNat_inj]
  change (r.at_ ys).toUInt64.toNat=r.hi ↔ _
  rw [UInt64.toNat_ofNat_of_lt' fits]
  unfold at_ width inRange at *;omega
end Request
end Within
end Cloning

end Vive.Core.Reference.Library.Collection
