-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Ordered.Domain

/-!
Each native postlude iteration reads precisely the first and current row, executes its declared operation and updates the first element. The proof threads the writable region and host state through both loops.
-/

namespace ViveProofs.Renderer.Views.Region.Ordered

open Vive Core Reference
open C.Views.Region (Args bytes layout width)
open C.Views.Region.Matrix (Kernel sizes)
open C.Views.Region.Ordered (Final Finish Runs admits element)
open Native.ViewC.Region.Matrix (recipe)
open Native.ViewC.Region.Ordered (tail)
open Reference.Ambient.Region.Ordered (write fold run)
open IEEE.Ambient (bits wordBits)
open Interleaving (Confined)
open Matrix (Buffers)
variable {k : Kernel} {args : Args} {views : Nat → ByteView} {m : Memory} {big : Bool} {i : UInt64}
variable {host : IEEE.Ambient.Formula.Host σ} {st last : σ} {out : Memory}
variable (ok : C.Views.Region.Matrix.valid k) (active : k.admits args) (mem : Buffers args views m)
include ok active mem

theorem evaluated (n : Nat) (todo : (args.values 2).toNat-i.toNat = n)
    (h : fold (recipe k) host (input args views m) i.toNat n st out last) :
    Finish k ⟨some big,true⟩ host args i st out.regions last ∧ Confined (Interleaving.covers (views 1)) m out := by
  induction n generalizing args m i st with
  | zero =>
    have end_ : ¬ i < args.values 2 := by rw [UInt64.lt_iff_toNat_lt]; omega
    change out = m ∧ last = st at h
    rw [h.1,h.2,←mem.heap]
    exact ⟨.done end_,.refl⟩
  | succ n ih =>
    have lt : i < args.values 2 := by rw [UInt64.lt_iff_toNat_lt]; omega
    have next := increment lt
    obtain ⟨v,mid,step_,rest⟩ := h
    let m' := write (recipe k) (input args views m) v
    let a := {args with heap := m'.regions}
    have rem : (a.values 2).toNat - (i+1).toNat = n := by dsimp only [a]; omega
    obtain ⟨save,edit⟩ := store (big := big) ok active mem lt v
    change fold (recipe k) host (input a views m') (i.toNat+1) n mid out last at rest
    rw [←next] at rest
    obtain ⟨rest',edits⟩ := ih (args := a) active (mem.next edit) rem rest
    exact ⟨.step lt (start ok active mem lt) (sample ok active mem lt) step_ save rest',edit.trans edits⟩

theorem traced (path : Finish k ⟨some big,true⟩ host args i st heap last) :
    ∃ out, heap = out.regions ∧
      fold (recipe k) host (input args views m) i.toNat ((args.values 2).toNat-i.toNat) st out last ∧
      Confined (Interleaving.covers (views 1)) m out := by
  induction path generalizing m with
  | done stop =>
    have same := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp stop)
    rw [Nat.sub_eq_zero_of_le same]
    exact ⟨m,mem.heap,⟨rfl,rfl⟩,.refl⟩
  | @step i args a b st v mid heap_ result last lt first second calc_ save path ih =>
    cases Option.some.inj (first.symm.trans (start ok active mem lt))
    cases Option.some.inj (second.symm.trans (sample ok active mem lt))
    let m' := write (recipe k) (input args views m) v
    obtain ⟨eq,edit⟩ := store (big := big) ok active mem lt v
    cases Option.some.inj (save.symm.trans eq)
    obtain ⟨out,same,next,edits⟩ := ih (m := m') active (mem.next edit)
    refine ⟨out,same,?_,edit.trans edits⟩
    have le := UInt64.lt_iff_toNat_lt.mp lt
    have inc := increment lt
    rw [show (args.values 2).toNat-i.toNat = (args.values 2).toNat-(i.toNat+1)+1 by omega]
    rw [inc] at next
    exact ⟨v,mid,calc_,next⟩

theorem computed (ran : run (recipe k) host (input args views m) st out last) :
    Runs k ⟨some big,true⟩ host args st out.regions last ∧ Confined (Interleaving.covers (views 1)) m out := by
  obtain ⟨m',mid,a,b⟩ := ran
  obtain ⟨p,edit⟩ := Matrix.evaluated (big := big) ok active mem _ rfl a
  obtain ⟨t,writes⟩ := evaluated (big := big) (args := {args with heap := m'.regions}) (i := 1) ok active (mem.next edit) _ rfl b
  exact ⟨⟨_,mid,p,t⟩,edit.trans writes⟩

theorem reflected (done : Runs k ⟨some big,true⟩ host args st heap last) :
    ∃ out, heap = out.regions ∧ run (recipe k) host (input args views m) st out last ∧ Confined (Interleaving.covers (views 1)) m out := by
  obtain ⟨_,mid,rows,final⟩ := done
  obtain ⟨m',rfl,first,edits⟩ := (Matrix.exact_rows ok active mem).mp rows
  obtain ⟨out,eq,v,after⟩ := traced (args := {args with heap := m'.regions}) ok active (mem.next edits) final
  exact ⟨out,eq,⟨m',mid,first,v⟩,edits.trans after⟩

end ViveProofs.Renderer.Views.Region.Ordered
