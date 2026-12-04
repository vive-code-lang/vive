-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Append.Model

/-! A split allocates for the suffix and keeps the prefix in the
    original allocation. The parts rejoin without another request. -/
namespace Vive.Core.Reference.Library.Collection

namespace Dense

namespace Append
theorem supplied (r : Request) (fits : r.dst.len+r.src.len≤r.dst.cap) : r.allocation=Capacity.retained r.reserve true := by
  have n : r.reserve.n.toNat=r.src.len := UInt64.toNat_ofNat_of_lt' (sized r.source)
  have next : Capacity.next r.reserve mode = r.dst.cap := by
    unfold Capacity.next
    change (if r.dst.len+r.reserve.n.toNat ≤ r.dst.cap then r.dst.cap else _) = _
    rw [n,if_pos fits]
  simp only [Request.allocation,Capacity.result,next,if_pos r.dest.2]
  simp [Capacity.acquire,Capacity.charge,Capacity.released,Request.reserve,Reference.request,Capacity.retained]
theorem prepaid (r : Request) (fits : r.dst.len+r.src.len≤r.dst.cap) :
    r.result = ⟨true,extend r.dst r.src.items.toList,prefix_ r.src 0,r.mem⟩ := by
  by_cases nil_ : r.src.len=0
  · have z : r.src.items=#[] := Array.eq_empty_of_size_eq_zero nil_
    have emp : prefix_ r.src 0=r.src := by
      have same : (r.src.items.toList.take 0).toArray=r.src.items := by simp [z]
      rw [prefix_,same]
    simp [Request.result,nil_,emp,z]
  simp [Request.result,nil_,Request.merged,Request.resized,Request.empty,supplied r fits,Capacity.retained,Request.reserve]
end Append

namespace Split
structure Request where
  src : Buffer
  valid : Valid src
  index : UInt64
  mem : Memory
  policy : RunPolicy
def Request.units (r : Request) := r.src.len-r.index.toNat
def Request.tail (r : Request) := suffix r.src r.index.toNat
def Request.front (r : Request) := prefix_ r.src r.index.toNat
def Request.fresh (r : Request) : Buffer := ⟨r.units,#[]⟩
def Request.back (r : Request) := extend r.fresh r.tail
abbrev Request.inside (r : Request) := r.index.toNat ≤ r.src.len
def Request.acquire (r : Request) := Reference.request r.policy r.mem r.units
def Request.ok (r : Request) := decide r.inside && r.acquire.1
def Request.after (r : Request) := if r.inside then r.acquire.2 else r.mem
def fields (r : Request) (ok : Bool) : Slots :=
  if ok then #[owned r.front,word r.index,owned r.back] else #[owned r.src,word r.index,none]
def spec (r : Request) : Adapter.Call :=
  ⟨fields r false,r.mem,r.policy,r.units,r.ok,fields r r.ok,r.after⟩
variable (r : Request)
@[simp] theorem count : r.tail.length=r.units := by simp [Request.tail,suffix,Request.units,Capacity.State.len]
theorem bound : r.units < UInt64.size := Nat.lt_of_le_of_lt (Nat.sub_le ..) (sized r.valid)
theorem before : r.front.items.toList=r.src.items.toList.take r.index.toNat := by simp [Request.front,prefix_]
theorem after : r.back.items.toList=r.src.items.toList.drop r.index.toNat := by
  simp [Request.back,Request.fresh,extend,Request.tail,suffix]
theorem sum : r.front.len+r.back.len=r.src.len := by
  change r.front.items.toList.length+r.back.items.toList.length=r.src.items.toList.length
  rw [before,after,←List.length_append,List.take_append_drop]
theorem valid_parts : Valid r.front ∧ Valid r.back := by
  have all := sum r
  have cap := r.valid.1
  have fit := r.valid.2
  have len : r.back.len = r.units := by simp [Request.back,Request.fresh,extend,Capacity.State.len,count]
  exact ⟨⟨by change r.front.len≤r.src.cap; omega,fit⟩,⟨by change r.back.len≤r.units; omega,by change r.units≤limit; unfold limit; omega⟩⟩
def rejoin : Append.Request := ⟨r.front,r.back,(valid_parts r).1,(valid_parts r).2,r.policy,r.after⟩
theorem rebuild : extend r.front r.back.items.toList=r.src := by
  unfold extend
  rw [before,after,List.take_append_drop]; rfl
theorem rejoins : (rejoin r).result=⟨true,r.src,r.fresh,r.after⟩ := by
  have space : (rejoin r).dst.len + (rejoin r).src.len ≤ (rejoin r).dst.cap := by
    change r.front.len + r.back.len ≤ r.src.cap; rw [sum]; exact r.valid.1
  rw [Append.prepaid _ space]
  change Append.State.mk true (extend r.front r.back.items.toList) (prefix_ r.back 0) r.after=_
  rw [rebuild]; simp [prefix_,Request.back,Request.fresh,extend]
end Split
end Dense

end Vive.Core.Reference.Library.Collection
