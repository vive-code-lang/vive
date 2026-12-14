-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Prefix.Run
import ViveProofs.Renderer.Views.Prefix.Residual

/-! Either the preheader falls through unchanged, or its
    vector and scalar tail match a complete internal passage. -/
namespace ViveProofs.Renderer.Views.Prefix
open Vive C.Views C.Views.Prefix
open Relocate (Covered)
open Lanes (cursor Space)
variable {p : Plan} {a : Shape w p} {s : Slots} {d : Descriptor} {m : Heap} {i hi z : UInt64}

theorem dispatch (h : At a s d hi i z) (back : 0 < d.len.toNat → ∃ q, Covered d q m)
    (result_ : word? w.vars a.result = some dest) (enabled : Bool) :
    p.run w ⟨loc,s,m⟩ enabled = some none ∨
      ∃ k left right, p.run w ⟨loc,s,m⟩ enabled = some (some (k+1,right)) ∧
        ScalarTrace w (k+1) ⟨p.fallback,s,m⟩ left ∧ Exit w.params.length left right := by
  let n := (p.window.count i hi d.len).toNat / 16
  unfold Plan.run
  simp only [integer h.index,integer h.limit,bind,Option.bind]
  split
  · exact .inl rfl
  rw [h.output]
  simp only [Option.bind,integer h.seed]
  split
  · exact .inl rfl
  rename_i active
  split
  · exact .inl rfl
  rename_i accepts
  have nz : 0 < n := by simp at active; unfold n; omega
  have len : 0 < n*16 := by omega
  have count : n*16 ≤ (p.window.count i hi d.len).toNat := Nat.div_mul_le_self _ _
  have room : Space i hi d.len (n*16) := Lanes.smaller (Lanes.window p.window (by omega)) count
  obtain ⟨q,valid⟩ := back (by have := room.2; omega)
  obtain ⟨t,out,u,body,live,state,slots,circuit⟩ := runTiles (Decidable.of_not_not accepts) valid room h
  let j := cursor i (n*16)
  have pos : j ≠ 0 := by
    intro bad
    have eq := Lanes.index room
    change j.toNat = _ at eq
    rw [bad,UInt64.toNat_zero] at eq
    omega
  have ready : Lanes.Readable d out := fun x small =>
    Option.isSome_iff_exists.mpr (live.load (UInt64.lt_iff_toNat_lt.mp small))
  obtain ⟨more,left,right,finish,tail_,agree⟩ :=
    residual state ((h.next j).put u) (slots.published state) ready pos result_
  let k := p.elapsed w i (n*16) + more
  have steps : k-1+1 = k := by have := elapsed p w i len; omega
  refine .inr ⟨k-1,left,right,?_,?_,agree⟩
  · rw [steps,body]
    simp only [Option.bind,Paint.storeSlot a.pos.2.1 (Paint.bound h.cursor),
      Paint.storeSlot a.pos.2.2.1 (Paint.bound (h.next (cursor i (n*16))).carry)]
    rw [tail_]
    rfl
  · rw [steps,show k = more + p.elapsed w i (n*16) by omega]
    exact circuit.then_ finish

end ViveProofs.Renderer.Views.Prefix
