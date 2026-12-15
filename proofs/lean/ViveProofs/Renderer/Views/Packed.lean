-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Packed.Guards
import ViveProofs.Renderer.Views.ByteSteps
import ViveProofs.Renderer.Views.Projection.Effect
import ViveProofs.Optimization.BitDemand.Lowered

/-! A complete packed transfer has the same continuation and heap on every host. -/
namespace ViveProofs.Renderer.Views.Packed
open Vive.Core

open Vive Reference Native
open C.Views (Vars Block)
open C.Views.Packed (locals)
open ViewC.Packed (room large either branch)
open ViveProofs.Optimization.BitDemand (Choice publish adjust_set physical window)
open Renderer.ByteAccess (payload)
variable {vars : Vars} {m : Memory} {s : Slots} {c : C.Views.Slots} {t : C.Views.Packed}

def Transfers (t : C.Views.Packed) (vars : Vars) (m : Memory) (c : C.Views.Slots) (yes no : Nat) (effect : Effect) (homes : Locations := none) :=
  ∃ out, (∀ host, C.Views.packed host vars c m.regions t =
    some ⟨C.label (if effect.ok then yes else no),out,effect.mem.regions⟩) ∧
    Storage vars.length effect.mem effect.slots out homes ∧ Effects vars c out m effect.mem

theorem Transfers.follows (h : Transfers t vars m c yes no effect homes) :
    Follows (.packed t) vars m c yes no effect homes := by
  obtain ⟨out,run_,frame⟩ := h
  exact ⟨out,by simp [Block.eval,run_],frame⟩

private theorem width (l : ByteLayout) : l.maxValue.toNat < 2^(8*l.bytes) := by cases l <;> decide

private theorem bound (v : ByteView) (m : Memory) (i : Nat) (f : Vive.Core.BitDemand.Footprint)
    (bits : 8*f.layout.bytes + f.shift ≤ 32) : (payload v m i f).toNat < 2^32 := by
  have hi := CopyBytes.value_fits v m (i+f.offset) f.layout
  have term := Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp hi) (width f.layout)
  have k : f.shift.toUInt64.toNat % 64 = f.shift := by simp; omega
  rw [payload,UInt64.toNat_shiftLeft,k,Nat.shiftLeft_eq]
  apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) bits)
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right term (Nat.two_pow_pos _)

abbrev retained (projected : Bool) (vars : Vars) (e : Effect) :=
  if projected then Projection.display vars e else e

private theorem unchanged (same : projected = true → Projection.represented vars s = s) :
    retained projected vars ⟨ok,s,m⟩ = ⟨ok,s,m⟩ := by
  cases projected
  · rfl
  · simp only [retained,↓reduceIte,Projection.display,same rfl]

private theorem assigned (same : projected = true → Projection.represented vars s = s)
    (fits : projected = false → C.Views.Fits vars dst x) :
    retained projected vars ⟨true,s.set! dst (some (.word x)),m⟩ =
      ⟨true,s.set! dst (some (.word (C.Views.convert (C.Views.word32 vars dst) x))),m⟩ := by
  cases projected
  · simp [retained,(fits rfl).exact]
  · simp only [retained,↓reduceIte,Projection.display]
    rw [←same rfl,Projection.write]

theorem selectedLoad {take : Choice} (h : Storage vars.length m s c homes) [Named homes vars]
    (shape : ViewC.selectedField (take l) bounds vars dst src index l yes no t projected)
    (fits : Vive.Core.BitDemand.Flow.fits l mask (take l))
    (positioned : bounds = false → Positioned s (.byteLoad dst src index l))
    (raw : runOp policy s m (.byteLoad dst src index l) = .ok effect)
    (same : projected = true → Projection.represented vars s = s := by simp) :
    Transfers t vars m c yes no (retained projected vars (publish take (.byteLoad dst src index l) effect)) homes := by
  obtain ⟨success,delta,move,layout,target,ptr,idx,test_⟩ := shape
  unfold ViewC.destination at target
  split at target <;> try contradiction
  rename_i place action
  obtain ⟨v,readV,rest⟩ := Result.bind_ok raw
  obtain ⟨x,readX,_⟩ := Result.bind_ok rest
  obtain ⟨d,found,_,enc,backed⟩ := h.binding readV ptr
  have off := integer (h.arg readX idx)
  have reach : bounds = false → x.toNat + l.bytes ≤ d.len.toNat := fun h =>
    enc.length.symm ▸ positioned h (width := l.bytes) rfl readV readX
  have chk := readTest (no := no) readX (sizeField found) reach
  rw [←test_,enc.length] at chk
  by_cases fail : v.length < x.toNat + l.bytes
  · simp [runOp,readV,readX,fail,bind,Except.bind,pure,Except.pure] at raw
    cases raw
    simp only [publish,Bool.false_eq_true,↓reduceIte,unchanged same]
    refine ⟨_,fun profile => ?_,h,.refl⟩
    simp [C.Views.packed,off,C.Views.Packed.arg,action,chk,fail,publish]
  · simp only [runOp,readV,readX,fail,↓reduceIte,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at raw
    cases raw
    have payload_ := physical (window fits) v m x.toNat
    simp only [publish,↓reduceIte,Vive.Core.BitDemand.Flow.loadSite,adjust_set,payload_]
    have cap : projected = false → C.Views.Fits vars dst (payload v m x.toNat (take l)) := fun exact_ low =>
      bound _ _ _ _ (by simpa [layout,move] using target.2 exact_ low)
    rw [assigned same cap]
    refine ⟨_,fun profile => ?_,h.updated (number_bound target.1) .word,.assign _ _⟩
    have room_ := (take l).within
    rw [fits.1] at room_
    have got := load (i := x) (skip := (take l).offset) (l := (take l).layout) enc backed (by omega) profile
    simp [C.Views.packed,off,C.Views.Packed.arg,action,chk,fail,C.Views.Packed.apply,found,layout,delta,move,
      got,success,payload,C.Views.putWord,target.1,h.physical_bound (number_bound target.1),guard]

theorem transfer (h : Storage vars.length m s c homes) [Named homes vars] (source : ViewC.packedWith bounds size vars yes no t op projected)
    (positioned : bounds = false → Positioned s op) (fits : size = false → Narrow s op)
    (ran : runOp policy s m op = .ok effect)
    (same : projected = true → Projection.represented vars s = s := by simp) :
    Transfers t vars m c yes no (retained projected vars effect) homes := by
  obtain ⟨success,delta,shift,field⟩ := source
  unfold ViewC.field at field
  split at field
  · rename_i dst src index l
    have form : ViewC.selectedField (.full l) bounds vars dst src index l yes no t projected :=
      ⟨success,delta,shift,field⟩
    have used : Vive.Core.BitDemand.Flow.fits l 0 (.full l) := by simp [Vive.Core.BitDemand.Flow.fits,Vive.Core.BitDemand.Footprint.full]
    simpa using selectedLoad (take := Vive.Core.BitDemand.Footprint.full) h form used positioned ran same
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
    · have outside : ¬(x.toNat + l.bytes ≤ v.length ∧ y ≤ l.maxValue) := by
        rcases fail with low | big
        · omega
        · exact fun h => (show ¬y ≤ l.maxValue from by simpa using big) h.2
      simp [runOp,readV,readX,readY,enc.external,outside,bind,Except.bind,pure,Except.pure] at ran
      cases ran
      rw [unchanged same]
      refine ⟨_,fun profile => ?_,h,.refl⟩
      simp [C.Views.packed,off,C.Views.Packed.arg,action,rhs,chk,fail]
    · have room_ : x.toNat + l.bytes ≤ v.length := by omega
      have small : y ≤ l.maxValue := by simpa using (not_or.mp fail).2
      have live := backed.live (i := x) (by have := ByteIO.width l; omega)
      rw [RepeatedStores.run_store_field readV readX readY room_ small enc.external] at ran
      cases ran
      rw [unchanged same]
      have edit := Interleaving.field (word := y) v live room_
      refine ⟨_,fun profile => ?_,h.after edit,.write (confined ptr editable enc edit)⟩
      have got := store (i := x) (skip := 0) (l := l) enc backed room_ profile y
      simp [C.Views.packed,off,C.Views.Packed.arg,action,rhs,chk,fail,C.Views.Packed.apply,editable,layout,delta,got,
        success]
  · contradiction

end ViveProofs.Renderer.Views.Packed
