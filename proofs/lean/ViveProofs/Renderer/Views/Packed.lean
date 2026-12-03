-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Packed.Guards
import ViveProofs.Renderer.Views.ByteSteps

/-! A complete packed transfer has the same continuation and heap on every host. -/
namespace ViveProofs.Renderer.Views.Packed
open Vive.Core

open Vive Reference Native
open C.Views (Vars Block)
open C.Views.Packed (locals)
open ViewC.Packed (room large either branch)
variable {vars : Vars} {m : Memory} {s : Slots} {c : C.Views.Slots} {t : C.Views.Packed}

def Transfers (t : C.Views.Packed) (vars : Vars) (m : Memory) (c : C.Views.Slots) (yes no : Nat) (effect : Effect) :=
  ∃ out, (∀ host, C.Views.packed host vars c m.regions t =
    some ⟨C.label (if effect.ok then yes else no),out,effect.mem.regions⟩) ∧
    Storage vars.length effect.mem effect.slots out ∧ Effects vars c out m effect.mem

theorem Transfers.follows (h : Transfers t vars m c yes no effect) :
    Follows (.packed t) vars m c yes no effect := by
  obtain ⟨out,run_,frame⟩ := h
  exact ⟨out,by simp [Block.eval,run_],frame⟩

theorem transfer (h : Storage vars.length m s c) (source : ViewC.packedWith bounds size vars yes no t op)
    (positioned : bounds = false → Positioned s op) (fits : size = false → Narrow s op)
    (ran : runOp policy s m op = .ok effect) : Transfers t vars m c yes no effect := by
  obtain ⟨success,delta,shift,field⟩ := source
  unfold ViewC.field at field
  split at field
  · rename_i dst src index l
    split at field <;> try contradiction
    rename_i place action
    obtain ⟨target,ptr,idx,layout,test_⟩ := field
    obtain ⟨v,readV,rest⟩ := Result.bind_ok ran
    obtain ⟨x,readX,_⟩ := Result.bind_ok rest
    obtain ⟨d,found,_,enc,backed⟩ := h.binding readV ptr
    have off := integer (h.arg readX idx)
    have reach : bounds = false → x.toNat + l.bytes ≤ d.len.toNat := fun h =>
      enc.length.symm ▸ positioned h (width := l.bytes) rfl readV readX
    have chk := readTest (no := no) readX (sizeField found) reach
    rw [←test_,enc.length] at chk
    by_cases fail : v.length < x.toNat + l.bytes
    · simp [runOp,readV,readX,fail,bind,Except.bind,pure,Except.pure] at ran
      cases ran
      refine ⟨_,fun profile => ?_,h,.refl⟩
      simp [C.Views.packed,off,C.Views.Packed.arg,action,chk,fail]
    · simp [runOp,readV,readX,fail,bind,Except.bind,pure,Except.pure] at ran
      cases ran
      refine ⟨_,fun profile => ?_,h.updated (number_bound target.1) .word,.assign _ _⟩
      have fit : C.Views.Fits vars dst (v.wordAt m x.toNat l) := fun low =>
        Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp (CopyBytes.value_fits ..)) (target.2 low)
      have got := load (i := x) (skip := 0) (l := l) enc backed (by omega) profile
      simp [C.Views.packed,off,C.Views.Packed.arg,action,chk,fail,C.Views.Packed.apply,found,layout,delta,got,
        h.boundedTarget target.1 fit,success,shift]
  · rename_i dst index val l
    split at field <;> try contradiction
    rename_i place action
    obtain ⟨ptr,idx,arg,layout,test_⟩ := field
    obtain ⟨v,readV,rest⟩ := Result.bind_ok ran
    obtain ⟨x,readX,tail⟩ := Result.bind_ok rest
    obtain ⟨y,readY,_⟩ := Result.bind_ok tail
    obtain ⟨d,found,editable,enc,backed⟩ := h.binding readV ptr
    have off := integer (h.arg readX idx)
    have rhs := integer (staged (i := x) (v := none) arg (h.arg readY arg))
    have reach : bounds = false → x.toNat + l.bytes ≤ d.len.toNat := fun h =>
      enc.length.symm ▸ positioned h (width := l.bytes) rfl readV readX
    have chk := writeTest (no := no) readX (sizeField found) reach (fun h => fits h readY)
    rw [←test_,enc.length] at chk
    by_cases fail : v.length < x.toNat + l.bytes ∨ l.maxValue < y
    · simp [runOp,readV,readX,readY,fail,bind,Except.bind,pure,Except.pure] at ran
      cases ran
      refine ⟨_,fun profile => ?_,h,.refl⟩
      simp [C.Views.packed,off,C.Views.Packed.arg,action,rhs,chk,fail]
    · have room_ : x.toNat + l.bytes ≤ v.length := by omega
      have small : y ≤ l.maxValue := by simpa using (not_or.mp fail).2
      have live := backed.live (i := x) (by have := ByteIO.width l; omega)
      rw [RepeatedStores.run_store_field readV readX readY room_ small] at ran
      cases ran
      have edit := Interleaving.field (word := y) v live room_
      refine ⟨_,fun profile => ?_,h.after edit,.write (confined ptr editable enc edit)⟩
      have got := store (i := x) (skip := 0) (l := l) enc backed room_ profile y
      simp [C.Views.packed,off,C.Views.Packed.arg,action,rhs,chk,fail,C.Views.Packed.apply,editable,layout,delta,got,
        success]
  · contradiction

end ViveProofs.Renderer.Views.Packed
