-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Shape
import ViveProofs.Renderer.Views.Mapping.Bound

/-! Two kernels implement the same transfer at the shortcut. The
    first returns directly. The other writes a sample XOR a
    captured word, which the actual preheader has tested to be zero. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping
variable {k : Kernel find} {x y : UInt64} {cap : Option UInt64}

def loadedArgs (k : Kernel find) (x : UInt64) (cap : Option UInt64) := (C.Views.initial k.worker (arguments x cap) #[]).slots

theorem readFirst : readWord (loadedArgs k x cap) 0 = some x := by
  cases cap <;> simp [loadedArgs,C.Views.initial,arguments,readWord,inherit,Value.inherit,Array.getElem?_append]

theorem readSecond : readWord (loadedArgs k x (some y)) 1 = some y := by
  simp [loadedArgs,C.Views.initial,arguments,readWord,inherit,Value.inherit,Array.getElem?_append]

private theorem putSame (key : word? vars dst = some i) (val : readWord slots i = some x) :
    putWord vars slots dst x = some slots := by
  unfold readWord at val
  split at val
  · rename_i value picked
    cases val
    obtain ⟨room,eq⟩ := Array.getElem?_eq_some_iff.mp picked
    rw [Paint.storeSlot key room]
    simp [Paint.slot,Array.setIfInBounds,room,←eq]
  · contradiction

private theorem unchanged (s : Slots) (first : word? vars a = some 0) (second : word? vars b = some 1)
    (target : word? vars p = some 0) (sample : readWord s 0 = some x) (cap_ : readWord s 1 = some 0) :
    compute vars s p (.binary .xor (.load (.outer a)) (.load (.outer b))) = some s := by
  have lhs := Renderer.Views.cell first sample
  have rhs := Renderer.Views.cell second cap_
  have val := integer ((eval_binary .xor lhs rhs).trans (Words.xor _ _))
  rw [UInt64.xor_zero] at val
  unfold compute
  rw [val,Option.some_bind]
  exact putSame target sample

theorem identical {zero : Bool} (shape : C.Views.Mapping.same k zero) (chosen : zero → cap = some 0) :
    ∃ n, ∀ x, k.invoke x cap = ⟨n,some (true,loadedArgs k x cap)⟩ := by
  unfold C.Views.Mapping.same at shape
  split at shape
  · rename_i direct
    exact ⟨1,fun v => by simp [Kernel.invoke,direct,Tree.apply,loadedArgs]⟩
  · rename_i key a b code
    obtain ⟨on,l,r,t⟩ := shape
    rw [chosen on]
    refine ⟨2,?_⟩
    intro x
    let s := loadedArgs k x (some 0)
    have old := unchanged s l r t (x:=x) readFirst readSecond
    change k.code.apply _ s = _
    simp [Tree.apply,code,old,Timed.next,s]
  · contradiction

def unedited (x : UInt64) (cap : Option UInt64) : Reply := ⟨true,x,cap⟩

private theorem carry (k : Kernel find) (x cap) :
    exchange lhs rhs x cap (true,loadedArgs k x cap) = unedited x cap := by
  cases cap <;> simp [exchange,returned,unedited,readFirst,readSecond]

def Passes (f : Method find w p) (cap : Option UInt64) :=
  ∀ x, f.apply x cap = ⟨(f.apply 0 cap).steps,some (unedited x cap)⟩

theorem preserved {f : Method find w p} {when_ : Bool} (static : C.Views.Mapping.same f.kernel when_) (gate : when_ → cap = some 0) :
    Passes f cap := by
  obtain ⟨n,h⟩ := identical static gate
  intro x
  simp [Method.apply,h,carry]

end ViveProofs.Renderer.Views.Mapping
