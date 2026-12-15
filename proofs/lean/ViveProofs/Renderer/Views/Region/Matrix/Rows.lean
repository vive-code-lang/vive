-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Matrix.Inputs

/-!
A matching fast invocation reads and writes the same rows as its reference fold. Only bytes within the destination can change. Every C outcome has a corresponding reference memory and conversely.
-/

namespace ViveProofs.Renderer.Views.Region.Matrix

open Vive Core Reference
open C.Views.Region (Args bytes layout width)
open C.Views.Region.Matrix (Kernel sizes Column Rows)
open Native.ViewC.Region.Matrix (recipe)
open IEEE.Ambient (bits wordBits)
open IEEE.Ambient.Reduction (fold)
open Interleaving (Confined)
variable {k : Kernel} {args : Args} {views : Nat → ByteView} {m : Memory} {big : Bool}
variable {host : IEEE.Ambient.Formula.Host σ} {last : σ} {out : Memory}
variable (ok : C.Views.Region.Matrix.valid k) (active : k.admits args) (mem : Buffers args views m)
variable {i : UInt64}
include ok active mem

theorem column {out : IEEE.Raw k.p} (row : i < args.values 2) :
    Column k ⟨some big,true⟩ host args i 0 (bits k.p k.seed) st out last ↔
      (recipe k).inner.sum (input args views m i) host st out last := by
  apply loop_fold (first := 0) _ (by simp)
  intro j _ lt
  simp only [buffered ok active mem row lt,Option.map,samples]

theorem evaluated (n : Nat) (todo : (args.values 2).toNat-i.toNat = n)
    (h : (recipe k).fold host (input args views m i) n st out last) :
    Rows k ⟨some big,true⟩ host args i st out.regions last ∧ Confined (Interleaving.covers (views 1)) m out := by
  induction n generalizing args m i st with
  | zero =>
    have end_ : ¬ i < args.values 2 := by rw [UInt64.lt_iff_toNat_lt]; omega
    change out = m ∧ last = st at h
    rw [h.1,h.2]
    rw [←mem.heap]
    exact ⟨.done end_,.refl⟩
  | succ n ih =>
    have lt : i < args.values 2 := by rw [UInt64.lt_iff_toNat_lt]; omega
    have next := increment lt
    obtain ⟨v,mid,step_,rest⟩ := h
    let m' := (recipe k).write (input args views m i) v
    let a := {args with heap := m'.regions}
    have rem : (a.values 2).toNat - (i+1).toNat = n := by dsimp only [a]; omega
    obtain ⟨save,edit⟩ := wrote (big := big) ok active mem lt v
    change (recipe k).fold host (input a views m' (i+1)) n mid out last at rest
    obtain ⟨tail,edits⟩ := ih (args := a) active (mem.next edit) rem rest
    exact ⟨.step lt ((column ok active mem lt).mpr step_) save tail,edit.trans edits⟩

theorem traced (path : Rows k ⟨some big,true⟩ host args i st heap last) :
    ∃ out, heap = out.regions ∧
      (recipe k).fold host (input args views m i) ((args.values 2).toNat-i.toNat) st out last ∧
      Confined (Interleaving.covers (views 1)) m out := by
  induction path generalizing m with
  | done stop =>
    have same := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp stop)
    rw [Nat.sub_eq_zero_of_le same]
    exact ⟨m,mem.heap,⟨rfl,rfl⟩,.refl⟩
  | @step i args st v mid heap_ result last lt read save path ih =>
    let m' := (recipe k).write (input args views m i) v
    obtain ⟨eq,edit⟩ := wrote (big := big) ok active mem lt v
    cases Option.some.inj (save.symm.trans eq)
    obtain ⟨out,same,tail,edits⟩ := ih (m := m') active (mem.next edit)
    refine ⟨out,same,?_,edit.trans edits⟩
    have le := UInt64.lt_iff_toNat_lt.mp lt
    have next := increment lt
    rw [show (args.values 2).toNat-i.toNat = (args.values 2).toNat-(i+1).toNat+1 by omega]
    exact ⟨v,mid,(column ok active mem lt).mp read,tail⟩

theorem exact_rows :
    Rows k ⟨some big,true⟩ host args 0 st heap last ↔
      ∃ out, heap = out.regions ∧ (recipe k).fold host (input args views m 0) (args.values 2).toNat st out last ∧
        Confined (Interleaving.covers (views 1)) m out := by
  constructor
  · exact traced ok active mem
  · rintro ⟨out,rfl,h,_⟩
    exact (evaluated ok active mem _ rfl h).1

end ViveProofs.Renderer.Views.Region.Matrix
