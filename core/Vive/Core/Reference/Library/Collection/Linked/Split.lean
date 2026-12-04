-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Append

/-! Splitting allocates space for the shorter partition. The prefix
    and suffix retain their original order. A refused cut or
    allocation returns the original list and a vacant output. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Split
open Transfer (Pair)
structure Request where
  src : Owned
  cut : UInt64
def length (x : Request) := x.src.length
def count (x : Request) := x.cut.toNat
def tail (x : Request) := length x-count x
def inside (x : Request) := count x≤length x
instance (x) : Decidable (inside x) := inferInstanceAs (Decidable (_≤_))
def amount (x : Request) := min (count x) (tail x)
def backward (x : Request) := decide (tail x≤count x)
theorem fit (x : Request) : amount x≤length x := by unfold amount tail; omega
theorem small_ (x : Request) : amount x<2^64 := Nat.lt_of_le_of_lt (fit x) (small x.src)
def create (x : Request) := Creation.Request.mk (amount x).toUInt64 x.src.policy x.src.mem
def allocation (x : Request) := Creation.spec (create x)
def issued (x : Request) := (allocation x).ok
def fresh (x : Request) : Owned :=
  ⟨⟨Creation.arena (create x),x.src.policy,(allocation x).final⟩,[],[],Arena.initial _ _ (by
    change (amount x).toUInt64.toNat≤limit
    rw [UInt64.toNat_ofNat_of_lt' (small_ x)]; exact Nat.le_trans (fit x) (cap _))⟩
def pair (x : Request) := (Transfer.pair (fresh x) x.src).flip
def move (x : Request) (b : Bool) := (pair x).step b (amount x)
def response (x : Request) (b : Bool) := Append.side (move x b) b
def result (x : Request) := response x (backward x)
def args (x : Request) := #[some x.src.arena.pack,word x.cut,none]
def out (x : Request) (p : Pair) := #[Transfer.src p,word x.cut,Transfer.dst p]
def accepted (x : Request) := decide (inside x) && issued x
def spec (x : Request) : Adapter.Call :=
  let ok := accepted x
  let final := if inside x then (allocation x).final else x.src.mem
  ⟨args x,x.src.mem,x.src.policy,amount x,ok,if ok then out x (result x) else args x,final⟩

theorem ready (x : Request) : (pair x).fits (amount x) := by
  refine ⟨fit x,?_⟩
  change 0+amount x ≤ (Array.replicate (amount x).toUInt64.toNat (none : Option Value)).size
  rw [Array.size_replicate,UInt64.toNat_ofNat_of_lt' (small_ x),Nat.zero_add]; exact Nat.le_refl _
theorem sequence (x : Request) (b : Bool) :
    orient b (move x b).src.contents=(orient b x.src.contents).drop (amount x) ∧
    orient b (move x b).dst.contents=(orient b x.src.contents).take (amount x) := by
  have h := Pair.sequence _ b _ (ready x)
  have eq : (pair x).src.contents=x.src.contents := rfl
  have empty : orient b (pair x).dst.contents=[] := by cases b <;> rfl
  rw [eq,empty,List.nil_append] at h
  exact h
theorem parts (x : Request) (h : inside x) :
    (result x).src.contents=x.src.contents.take (count x) ∧ (result x).dst.contents=x.src.contents.drop (count x) := by
  obtain ⟨p,q⟩ := sequence x (backward x)
  simp only [result,response]
  by_cases le : tail x≤count x
  · have size : amount x=tail x := Nat.min_eq_right le
    have len : x.src.contents.length-tail x=count x := by rw [size_]; unfold inside length at h; unfold tail length; omega
    have side : backward x=true := decide_eq_true le
    simp only [side,orient,↓reduceIte,size] at p q
    rw [List.drop_reverse,len] at p
    rw [List.take_reverse,len] at q
    rw [side]; exact ⟨List.reverse_inj.mp p,List.reverse_inj.mp q⟩
  · have size : amount x=count x := Nat.min_eq_left (by omega)
    have side : backward x=false := decide_eq_false le
    rw [side,size] at p q
    rw [side]; exact ⟨q,p⟩
theorem lengths (x : Request) (h : inside x) :
    (result x).src.length=count x ∧ (result x).dst.length=tail x := by
  obtain ⟨p,q⟩ := parts x h
  rw [←size_ (result x).src,←size_ (result x).dst,p,q,List.length_take,List.length_drop,size_]
  exact ⟨Nat.min_eq_left h,rfl⟩
theorem memory (x : Request) : (result x).src.mem=(allocation x).final := by
  have m := Pair.step_mem (pair x) (amount x) (backward x)
  change (move x (backward x)).src.mem=(allocation x).final at m
  unfold result response Append.side; split
  · exact m
  · exact (move x _).memory.trans m
theorem frame (x : Request) (h : accepted x) : (spec x).out=out x (result x) ∧ (spec x).final=(result x).src.mem := by
  have valid : inside x := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  simp [spec,h,valid,memory]
end Split
end Linked

end Vive.Core.Reference.Library.Collection
