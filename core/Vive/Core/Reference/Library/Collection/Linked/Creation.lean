-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Provision

/-! The list constructor’s published empty record establishes the
    directory invariant from its staged allocation plan. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Creation
structure Request where
  capacity : UInt64
  policy : RunPolicy := {}
  mem : Memory := {}
def input (r : Request) : Input := {scalar:=fun _ => r.capacity,policy:=r.policy,mem:=r.mem}
def plan (r : Request) := Construction.Linked.expected (input r)
def spec (r : Request) := (plan r).spec (input r)
def arena (r : Request) := Arena.empty r.mem.owners r.capacity.toNat
theorem bounded (h : (spec r).ok) : r.capacity.toNat≤limit := by
  obtain ⟨ds,ok,_⟩ := (plan r).acquired h
  change (if 2*r.capacity.toNat<2^64 then some _ else none)=some ds at ok
  split at ok
  · unfold limit; omega
  · contradiction
def made (r : Request) (h : (spec r).ok) : Owned :=
  ⟨⟨arena r,r.policy,(spec r).final⟩,[],[],Arena.initial _ _ (bounded h)⟩
theorem result (h : (spec r).ok) : (spec r).out=#[some (made r h).arena.pack,word r.capacity] := by
  obtain ⟨_,_,eq,_⟩ := (plan r).acquired h
  unfold spec; rw [eq]
  have count := (made r h).managed.active.count
  change (plan r).out=#[some (arena r).pack,word r.capacity]
  change (arena r).count=0 at count
  rw [Arena.pack,count]; rfl
def expected (r : Request) (h : (spec r).ok) : Adapter.Call :=
  ⟨#[none,word r.capacity],r.mem,r.policy,0,true,#[some (made r h).arena.pack,word r.capacity],(made r h).mem⟩
theorem exact (h : (spec r).ok) : spec r=expected r h := by
  have same := result h
  have fields : (spec r).args=#[none,word r.capacity] ∧ (spec r).initial=r.mem ∧ (spec r).policy=r.policy ∧ (spec r).units=0 := by
    unfold spec Construction.Plan.spec; split <;> exact ⟨rfl,rfl,rfl,rfl⟩
  change Adapter.Call.mk (spec r).args (spec r).initial (spec r).policy (spec r).units (spec r).ok (spec r).out (spec r).final=_
  rw [fields.1,fields.2.1,fields.2.2.1,fields.2.2.2,h,same]; rfl
end Creation
end Linked

end Vive.Core.Reference.Library.Collection
