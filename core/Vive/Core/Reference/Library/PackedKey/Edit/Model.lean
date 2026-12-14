-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Blend.Edit

/-! At most eight bytes starting at an arbitrary offset span one
    word or two. A zero-length or refused edit writes neither. -/
namespace Vive.Core.Reference.Library.PackedKey.Edit
open Bytes.Lanes

structure Request extends Element.Input where
  wire : UInt64
  count : UInt64
namespace Request
variable (x : Request)

def start := x.i.toNat
def n := x.count.toNat
def valid := x.start+x.n≤x.k.size.toNat ∧ x.n≤8
instance : Decidable x.valid := inferInstanceAs (Decidable (_≤_ ∧ _≤_))
def slot := x.start/8
def skip := x.start%8
def first := min x.n (8-x.skip)
def second := x.n-x.first
def tail := forward x.wire x.first
def leading := x.k.blend x.slot x.skip x.first x.wire
def trailing := x.leading.blend (x.slot+1) 0 x.second x.tail
def result := if x.valid ∧ x.n>0 then if x.first<x.n then x.trailing else x.leading else x.k
def args (k : Key) := #[some (ContentKey.stored k),word x.i,word x.wire,word x.count]
def spec : Adapter.Call := ⟨x.args x.k,x.mem,x.policy,0,decide x.valid,x.args x.result,x.mem⟩

theorem offset : 8*x.slot+x.skip=x.start := by unfold slot skip;omega
theorem front (ok : x.valid) (nz : 0<x.n) :
    x.slot<x.k.data.cells.size ∧ 0<x.first ∧ x.skip+x.first≤8 := by
  rw [x.sized];unfold valid at ok;unfold slot extent first skip;omega
theorem back (ok : x.valid) (two : x.first<x.n) :
    x.slot+1<x.leading.data.cells.size ∧ 0<x.second ∧ x.second≤8 ∧ 8*(x.slot+1)=x.start+x.first := by
  rw [leading,Key.capacity,x.sized]
  unfold valid at ok;unfold first skip at two
  unfold second first skip slot extent;omega
theorem form : x.result.size=x.k.size ∧ x.result.data.id=x.k.data.id ∧ x.result.data.cells.size=x.k.data.cells.size := by
  unfold result;split
  · split <;>simp [leading,trailing]
  · exact ⟨rfl,rfl,rfl⟩

private theorem head (ok : x.valid) (nz : 0<x.n) :
    x.leading.octet i=if x.start≤i ∧ i<x.start+x.first then bytes x.wire (i-x.start) else x.k.octet i := by
  obtain ⟨slot_,pos,fit⟩ := x.front ok nz
  rw [leading,Key.updated _ slot_ pos fit,x.offset]

theorem updates (ok : x.valid) :
    x.result.octet i=if x.start≤i ∧ i<x.start+x.n then bytes x.wire (i-x.start) else x.k.octet i := by
  unfold result
  by_cases nz : 0<x.n
  · rw [if_pos ⟨ok,nz⟩]
    by_cases two : x.first<x.n
    · obtain ⟨slot_,pos,fit,step⟩ := x.back ok two
      have stop : x.start+x.first+x.second=x.start+x.n := by unfold second;omega
      rw [if_pos two,trailing,Key.updated _ slot_ pos (show 0+x.second≤8 by omega),Nat.add_zero,step,stop]
      by_cases end_ : x.start+x.first≤i ∧ i<x.start+x.n
      · rw [if_pos end_,if_pos (by omega),tail,next _ (by have := ok.2;omega)]
        congr 1;omega
      · rw [if_neg end_,x.head ok nz]
        by_cases mid : x.start≤i ∧ i<x.start+x.first
        · rw [if_pos mid,if_pos (by omega)]
        · rw [if_neg mid,if_neg (by omega)]
    · have e : x.first=x.n := by unfold first at two ⊢;omega
      rw [if_neg two,x.head ok nz,e]
  · rw [if_neg (by omega),if_neg (by omega)]

theorem padded (h : x.k.padded) : x.result.padded := by
  intro i lo hi
  rw [x.form.1] at lo;rw [x.form.2.2] at hi
  by_cases ok : x.valid
  · rw [x.updates ok,if_neg (by have := ok.1;omega)];exact h _ lo hi
  · simp only [result,ok,false_and,↓reduceIte];exact h _ lo hi
end Request
end Vive.Core.Reference.Library.PackedKey.Edit
