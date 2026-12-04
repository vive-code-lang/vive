-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Ordered.Fold
import ViveProofs.Arithmetic.Ambient.Region.Ordered.Execution

/-!
Link a complete selected matrix worker to its C operation, including the optional ordered postlude. A common reply publishes the number of rows and the updated bytes.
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
open Native.ViewC.Region.Ordered (Body)
open C.Views.Region.Ordered (perform accepts)
variable {f : Option Final} {p : Checked} {q : CheckedProc} {oracle : Provider.Oracle σ}
  (code : Body k p q f) (service_ : ∀ op, oracle (.ambient op) = Reference.Ambient.serve host (.ambient op))
  (ok_ : accepts k f args)
include ok mem code service_ ok_

theorem equivalent :
    Matrix.Observes k p policy oracle q args views m st res out last ↔
      perform k f ⟨some big,true⟩ host args st out.regions last ∧
        Confined (Interleaving.covers (views 1)) m out ∧ res = Matrix.result k args views m := by
  cases f with
  | none => exact Matrix.equivalent ok ok_ mem code (service_ _)
  | some f =>
    have active := (guard_ ok).mp ok_
    have iff_ := ViveProofs.Arithmetic.Ambient.Region.Ordered.execution (policy := policy) (st := st)
      (res := res) (mem := out) (last := last) code (service_ _) (service_ _) (ready ok active mem f) rfl
    change Matrix.Observes k p policy oracle q args views m st res out last ↔
      run (recipe k) host (input args views m) st out last ∧ res = Matrix.result k args views m at iff_
    rw [iff_]
    constructor
    · rintro ⟨h,rfl⟩
      obtain ⟨ran,edit⟩ := computed (big := big) ok active mem h
      exact ⟨ran,edit,rfl⟩
    · rintro ⟨ran,edit,rfl⟩
      obtain ⟨out',eq,h,edit'⟩ := reflected ok active mem ran
      have e : out' = out := edit'.frame.trans ((congrArg (fun regions => {m with regions}) eq.symm).trans edit.frame.symm)
      exact ⟨e ▸ h,rfl⟩

omit code service_ in
theorem confined (ran : perform k f ⟨some big,true⟩ host args st heap last) :
    ∃ mem', heap = mem'.regions ∧ Confined (Interleaving.covers (views 1)) m mem' := by
  cases f with
  | none =>
    obtain ⟨mem',eq,_,edit⟩ := (Matrix.exact_rows ok ok_ mem).mp ran
    exact ⟨mem',eq,edit⟩
  | some f =>
    obtain ⟨mem',eq,_,edit⟩ := reflected ok ((guard_ ok).mp ok_) mem ran
    exact ⟨mem',eq,edit⟩

end ViveProofs.Renderer.Views.Region.Ordered
