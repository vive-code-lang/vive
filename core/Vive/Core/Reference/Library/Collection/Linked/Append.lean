-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Transfer

/-! Append chooses the larger list’s arena and reserves the total
    length before moving items. It moves the shorter list in the
    direction that yields receiver followed by donor. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
open Transfer (Pair)
@[simp] theorem size_ (x : Owned) : x.contents.length=x.length := by simp [Owned.contents,Owned.length]
theorem cap (x : Owned) : x.length≤limit := x.managed.active.bounded
theorem small (x : Owned) : x.length<2^64 := by have h := cap x; unfold limit at h; omega
@[simp] theorem nil_ {x : Owned} (h : x.length=0) : (x:Owned).contents=[] := List.length_eq_zero_iff.mp (by rw [size_,h])

namespace Append
def side (x : Pair) (rev : Bool) := if rev then x else x.flip
def total (x : Pair) := x.src.length+x.dst.length
def reverse (x : Pair) := decide (x.src.length<x.dst.length)
def amount (x : Pair) := min x.src.length x.dst.length
def request (x : Pair) := x.dst.request (total x).toUInt64
def ok (x : Pair) := (Reserve.after (request x)).ok
def prepare (x : Pair) := x.right (x.dst.grow (total x).toUInt64)
def finish (p : Pair) (rev : Bool) := (prepare p).step rev p.src.length
inductive Route where
  | keep | swap | send (reverse ok : Bool)
  deriving DecidableEq
def sending (x : Pair) (b : Bool) := Route.send b (ok (side x b))
def route (x : Pair) :=
  if x.dst.length=0 then .keep else if x.src.length=0 then .swap else sending x (decide (x.src.length<x.dst.length))
def Route.ok : Route → Bool | .send _ v => v | _ => true
def Route.result (x : Pair) : Route → Pair
  | .keep => x | .swap => x.flip
  | .send b true => (finish (side x b) b).flip
  | .send b false => side (prepare (side x b)) b
def result (x : Pair) := (route x).result x
def spec (x : Pair) : Adapter.Call :=
  let out := result x
  ⟨Transfer.pairSlots x,x.src.mem,x.src.policy,amount x,(route x).ok,Transfer.pairSlots out,out.src.mem⟩

theorem fits (x : Pair) : total x<2^64 := by
  have h := cap x.src; have g := cap x.dst; unfold total; unfold limit at *; omega
theorem ready {p : Pair} (h : ok p) : (prepare p).fits p.src.length := by
  have bound := Reserve.ensures (request p) h
  change (total p).toUInt64.toNat≤(prepare p).dst.arena.cap at bound
  rw [UInt64.toNat_ofNat_of_lt' (fits p)] at bound
  change p.src.length≤p.src.length ∧ p.dst.length+p.src.length≤_
  unfold total at bound
  exact ⟨Nat.le_refl _,by omega⟩
theorem completed {p : Pair} (h : ok p) (rev : Bool) :
    (finish p rev).src.contents=[] ∧
    (finish p rev).dst.contents=(if rev then p.src.contents++p.dst.contents else p.dst.contents++p.src.contents) := by
  obtain ⟨src,dst⟩ := Pair.sequence _ rev _ (ready h)
  let first := orient rev p.src.contents
  let second := orient rev p.dst.contents
  change orient rev (finish p rev).src.contents=first.drop p.src.length at src
  change orient rev (finish p rev).dst.contents=second++first.take p.src.length at dst
  have len : first.length=p.src.length := by cases rev <;> simp [first,orient]
  rw [←len,List.drop_length] at src
  rw [←len,List.take_length] at dst
  cases rev
  · exact ⟨src,dst⟩
  · exact ⟨by simpa [orient] using src,by simpa [orient,first,second] using congrArg List.reverse dst⟩
def expected (x : Pair) (ok : Bool) (out : Pair) :=
  if ok then out.src.contents=x.src.contents++x.dst.contents ∧ out.dst.contents=[]
  else out.src.contents=x.src.contents ∧ out.dst.contents=x.dst.contents
theorem moved (x : Pair) (b : Bool) : expected x (sending x b).ok ((sending x b).result x) := by
  unfold sending
  cases p : ok (side x b)
  · cases b <;> exact ⟨rfl,rfl⟩
  · obtain ⟨l,r⟩ := completed p b
    cases b <;> exact ⟨r,l⟩
theorem concatenates (x : Pair) : expected x (route x).ok (result x) := by
  unfold result route
  split
  · rename_i z; simp [Route.ok,Route.result,expected,nil_ z]
  · split
    · rename_i z; simp [Route.ok,Route.result,expected,Pair.flip,nil_ z]
    · exact moved x _
end Append
end Linked

end Vive.Core.Reference.Library.Collection
