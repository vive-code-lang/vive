-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Rectangle.Scheduled

/-! Capture an initialized header. The selected edge determines
    a backed source and destination at every admitted point. -/
namespace ViveProofs.Renderer.Views.Rectangle
open Vive C.Views C.Views.Rectangle

def Available (vars : Vars) (s : Slots) (m : Heap) (edit : Bool) (spec : Option Port) :=
  ∃ d, port vars s edit spec = some d ∧ (spec.isSome → ByteCopy.Lives d m d.len)

structure Ready (q : Plan) (vars : Vars) (s : Slots) (m : Heap) : Prop where
  size : vars.length ≤ s.size
  cursor : ∃ idx, word q.outer vars s = some idx
  rows : ∃ num, word q.rows vars s = some num
  cols : ∃ num, word q.cols vars s = some num
  input : Available vars s m false q.input
  output : Available vars s m true q.output

theorem opened (c : Check find w q) (h : Ready q w.vars f.slots f.heap) : q.open? w.vars f.slots = some none ∨
    ∃ j k dest, q.open? w.vars f.slots = some (some j) ∧ q.run find w f j = ⟨k+1,some dest⟩ ∧
      Program.Passage find Packed.portable (k+1) (.go w {f with label := q.fallback} ks) (.go w dest ks) := by
  obtain ⟨width,⟨i,idx⟩,⟨r,ar⟩,⟨k,ak⟩,⟨src,sa,sa_⟩,⟨dst,da,da_⟩⟩ := h
  let j := Job.mk r k src dst
  simp only [Plan.open?,ar,ak,idx,sa,da,Option.bind_eq_bind,Option.some_bind]
  by_cases yes : C.Views.Rectangle.test q j i
  · have m : Holds q j f.heap f.heap := ⟨supplied yes.2.2.2.2.2.1 sa_,supplied yes.2.2.2.2.2.2 da_,fun _ _ _ _ => rfl⟩
    have base : Board q w.vars j f.slots f.slots c.out := ⟨⟨width,ar,ak,sa,da⟩,rfl,fun _ _ => rfl⟩
    have zero := yes.1
    rw [if_pos yes]
    rw [zero] at idx yes
    have key_ : readWord f.slots c.i = some 0 := by simpa [word,C.Views.Affine.Key.get,key c.outer] using idx
    obtain ⟨dest,ran,path_⟩ := replay (l:=f.label) (ks:=ks) c base m key_ yes
    exact .inr ⟨_,_,dest,rfl,ran,path_⟩
  · rw [if_neg yes];exact .inl rfl

end ViveProofs.Renderer.Views.Rectangle
