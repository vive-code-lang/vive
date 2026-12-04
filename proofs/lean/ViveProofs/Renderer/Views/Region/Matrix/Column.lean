-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Matrix.Inputs

/-!
The C data helper accumulates each row in increasing column order, with one host evaluation of the selected arithmetic expression per column.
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
variable {host : IEEE.Ambient.Formula.Host σ} {last : σ} {out : IEEE.Raw k.p}
variable (ok : C.Views.Region.Matrix.valid k) (active : k.admits args) (mem : Buffers args views m)
variable {i : UInt64} (row : i < args.values 2)
include ok active mem row

private theorem computes (n : Nat) (j : UInt64) (sum : IEEE.Raw k.p) (st : σ)
    (todo : (args.values 3).toNat-j.toNat = n) :
    Column k ⟨some big,true⟩ host args i j sum st out last ↔
      fold host k.p k.expr ((recipe k).inner.samples (input args views m i)) j.toNat sum n st out last := by
  induction n generalizing j sum st with
  | zero =>
    have exit_ : ¬ j < args.values 3 := by rw [UInt64.lt_iff_toNat_lt]; omega
    constructor
    · intro seq
      cases seq with
      | done => exact ⟨rfl,rfl⟩
      | step lt => contradiction
    · rintro ⟨rfl,rfl⟩
      exact .done exit_
  | succ n ih =>
    have lt : j < args.values 3 := by rw [UInt64.lt_iff_toNat_lt]; omega
    have next := increment lt
    have left : (args.values 3).toNat-(j+1).toNat = n := by omega
    have after := fun v state => ih (j+1) v state left
    rw [next] at after
    have read := buffered (big := big) ok active mem row lt
    rw [fold,samples]
    constructor
    · intro seq
      cases seq with
      | done => contradiction
      | step _ load step_ tail =>
        cases Option.some.inj (load.symm.trans read)
        exact ⟨_,_,step_,(after _ _).mp tail⟩
    · rintro ⟨x,mid,step_,rest⟩
      exact .step lt read step_ ((after _ _).mpr rest)

theorem column :
    Column k ⟨some big,true⟩ host args i 0 (bits k.p k.seed) st out last ↔
      (recipe k).inner.sum (input args views m i) host st out last :=
  computes ok active mem row _ _ _ _ rfl

end ViveProofs.Renderer.Views.Region.Matrix
