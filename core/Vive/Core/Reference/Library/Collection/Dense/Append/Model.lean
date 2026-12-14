-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Move
import Vive.Core.Reference.Library.Collection.Capacity.Laws
import Vive.Core.Reference.Library.Collection.Delegate

/-! Appending preserves both buffers on reserve refusal. A
    successful append transfers the entire donor in order and
    retains its emptied allocation for reuse. -/
namespace Vive.Core.Reference.Library.Collection

namespace Dense

abbrev Valid (v : Buffer) := v.valid .vector
abbrev limit := Capacity.Style.limit .vector
theorem sized (h : Valid v) : v.len < UInt64.size :=
  Nat.lt_of_le_of_lt (Nat.le_trans h.1 h.2) (by decide)
namespace Append
open Capacity (Result_)
structure Request where
  dst : Buffer
  src : Buffer
  dest : Valid dst
  source : Valid src
  policy : RunPolicy
  mem : Memory
abbrev mode := Capacity.Mode.reserve false
abbrev reserve := Capacity.spec .vector mode
def reserve? := Delegate.lift (c:=Capacity.resize .vector mode) reserve Capacity.Request.input
  (Capacity.exact .vector mode (by intro _; simp [mode]))
def Request.reserve (r : Request) : Capacity.Request .vector := ⟨r.dst,r.dest,r.src.len.toUInt64,r.policy,r.mem⟩
def Request.allocation (r : Request) := Capacity.result r.reserve mode
def Request.resized (r : Request) := {r.dst with cap:=r.allocation.cap}
def Request.merged (r : Request) := extend r.resized r.src.items.toList
def Request.empty (r : Request) := prefix_ r.src 0
def fields (a b : Buffer) := #[owned a,owned b]
structure State where
  ok : Bool
  dst : Buffer
  src : Buffer
  mem : Memory
def Request.result (r : Request) : State :=
  if r.src.len=0 then ⟨true,r.dst,r.src,r.mem⟩
  else if r.allocation.ok then ⟨true,r.merged,r.empty,r.allocation.mem⟩
  else ⟨false,r.dst,r.src,r.allocation.mem⟩
def spec (r : Request) : Adapter.Call :=
  let v := r.result
  ⟨fields r.dst r.src,r.mem,r.policy,r.src.len,v.ok,fields v.dst v.src,v.mem⟩
theorem space (r : Request) (h : r.allocation.ok) : r.resized.len + r.src.items.toList.length ≤ r.resized.cap := by
  have room := Capacity.enough r.reserve false
  have got := Capacity.granted r.reserve h
  change r.dst.len+r.src.len.toUInt64.toNat≤_ at room
  rw [UInt64.toNat_ofNat_of_lt' (sized r.source),←got.1] at room
  exact room
theorem refused (r : Request) (h : r.allocation.ok=false) : r.resized=r.dst := by
  unfold Request.resized Request.allocation
  rw [(Capacity.denied r.reserve h).1]; rfl
theorem accepted (r : Request) (yes : r.result.ok) :
    r.result.dst.items=r.dst.items++r.src.items ∧ r.result.src.items=#[] ∧ r.result.src.cap=r.src.cap := by
  by_cases empty : r.src.len=0
  · have z : r.src.items=#[] := Array.eq_empty_of_size_eq_zero empty
    simp [Request.result,empty,z]
  have ok : r.allocation.ok := by
    apply Classical.byContradiction
    intro no
    simp [Request.result,empty,no] at yes
  simp [Request.result,empty,ok,Request.merged,Request.resized,extend,Request.empty,prefix_]
theorem declined (r : Request) (no : r.result.ok=false) :
    r.result.dst=r.dst ∧ r.result.src=r.src ∧ r.result.mem.held=r.mem.held := by
  unfold Request.result at no ⊢
  split at no
  · contradiction
  rename_i nonempty
  split at no
  · contradiction
  rename_i fail
  simp only [nonempty,fail,Bool.false_eq_true,↓reduceIte,true_and]
  unfold Request.allocation
  rw [(Capacity.denied r.reserve (Bool.eq_false_iff.mpr fail)).2]
  rfl
theorem valid (r : Request) : Valid r.result.dst ∧ Valid r.result.src := by
  unfold Request.result
  split
  · exact ⟨r.dest,r.source⟩
  split
  · rename_i yes
    have room := space r yes
    have bound := Capacity.invariant r.reserve mode
    refine ⟨⟨?_,bound.2⟩,⟨Nat.zero_le _,r.source.2⟩⟩
    simpa [Request.merged,extend,Capacity.State.len] using room
  · exact ⟨r.dest,r.source⟩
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
end Dense

end Vive.Core.Reference.Library.Collection
