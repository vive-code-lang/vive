-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Directory

/-! Capacity selection starts at the current capacity and
    doubles, rounding an initial small allocation up to four.
    Insertion uses a fourfold step on a full set. Both check
    representability of the three-word metadata layout first. -/
namespace Vive.Core.Reference.Library.WordSet.Growth

def factor (quad : Bool) := if quad then 4 else 2
def shift (quad : Bool) : UInt64 := if quad then 2 else 1
def possible (quad : Bool) (cap : Nat) := cap ≤ limit / factor quad
instance (b) (n) : Decidable (possible b n) := inferInstanceAs (Decidable (_ ≤ _))
def size (b : Bool) (n : Nat) := max 4 (n*factor b)
theorem bounded (h : possible b n) : size b n ≤ limit := by
  cases b <;> unfold size possible factor limit at * <;> simp at * <;> omega
theorem larger (b : Bool) (n : Nat) : n < size b n := by
  cases b <;> simp [size,factor] <;> omega
theorem enough (b : Bool) (n) : max 1 n * 2 ≤ size b n := by
  cases b <;> simp [size,factor] <;> omega

structure Width where
  ok : Bool
  value : Nat
def once (b : Bool) (n : Nat) : Width := if possible b n then ⟨true,size b n⟩ else ⟨false,n⟩
def choose (cap need : Nat) : Width :=
  if need ≤ cap then ⟨true,cap⟩
  else if possible false cap then choose (size false cap) need else ⟨false,cap⟩
termination_by limit-cap
decreasing_by
  have := bounded (show possible false cap by assumption)
  have := larger false cap
  omega

def Suitable (c n : Nat) (w : Width) := c ≤ w.value ∧ w.value ≤ limit ∧
  if w.ok then n ≤ w.value else w.value < n ∧ ¬possible false w.value

theorem suits (cap need : Nat) (le : cap≤limit) : Suitable cap need (choose cap need) := by
  induction cap using choose.induct need with
  | case1 cap h => rw [choose,if_pos h]; exact ⟨Nat.le_refl _,le,h⟩
  | case2 cap h k ih =>
    rw [choose,if_neg h,if_pos k]
    obtain ⟨lt,ok,claim⟩ := ih (bounded k)
    exact ⟨Nat.le_trans (Nat.le_of_lt (larger ..)) lt,ok,claim⟩
  | case3 cap h k =>
    rw [choose,if_neg h,if_neg k]
    exact ⟨Nat.le_refl _,le,Nat.lt_of_not_ge h,k⟩

structure Input where
  cap : Nat
  valid : cap ≤ limit
  need : UInt64
  policy : RunPolicy
  mem : Memory
def Input.width (x : Input) := choose x.cap x.need.toNat
def Input.next (x : Input) (p : possible false x.cap) : Input := {x with cap := size false x.cap, valid := bounded p}
def Input.step (x : Input) (b : Bool) := once b x.cap
def args (cap : Nat) (n : UInt64) := #[word cap.toUInt64,word n]
def spec (x : Input) : Adapter.Call :=
  ⟨args x.cap x.need,x.mem,x.policy,0,x.width.ok,args x.width.value x.need,x.mem⟩
def stepSpec (q : Bool) (x : Input) : Adapter.Call :=
  ⟨args x.cap (shift q),x.mem,x.policy,0,(x.step q).ok,args (x.step q).value (shift q),x.mem⟩

end Vive.Core.Reference.Library.WordSet.Growth
