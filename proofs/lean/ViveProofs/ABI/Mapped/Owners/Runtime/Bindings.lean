-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Owners.Runtime
import ViveProofs.Renderer.Words.Algebra

/-! Evaluation of the scalar expressions in the parsed allocation
helper, including the short-circuit null check and size_t casts. -/
namespace ViveProofs.ABI.Mapped.Owners.Header

open Vive.C.Scalar (Expr Lookup truth)
open Vive.C.Mapped.Owners (Allocator Ledger Flavor Buffer)
open Vive.C.Mapped.Owners.Runtime
open Renderer.Workers (WordVal word_cast)
variable {get : Lookup} {n : UInt64} {o p : Bool}

theorem words : WordVal (input n o p) Expected.words n := rfl

private theorem cap : WordVal get (.binary .div Expected.maxSize Expected.width) Vive.C.Mapped.Owners.limit.toUInt64 := rfl

private theorem truth_flag (v : Bool) : ((truth v).val != 0) = v := by cases v <;> rfl

theorem tooLarge : flag (input n o p) Expected.tooLarge = some (decide (Vive.C.Mapped.Owners.limit < n.toNat)) := by
  have eq := (Renderer.eval_binary .gt (words (n := n) (o := o) (p := p)) cap).trans (Renderer.Words.gt _ _)
  have size : Vive.C.Mapped.Owners.limit.toUInt64.toNat = Vive.C.Mapped.Owners.limit := rfl
  simp [flag,Expected.tooLarge,eq,size,truth_flag]

theorem nonempty : flag (input n o p) Expected.words = some (decide (n.toNat ≠ 0)) := by
  change some ((n.toNat : Int) != 0) = _
  apply congrArg some
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem overwrite : flag (input n o p) Expected.overwritten = some o := by
  change some ((truth o).val != 0) = _
  rw [truth_flag]

theorem failed : flag (input n o p) Expected.failed = some (decide (n.toNat ≠ 0) && !p) := by
  have pointer : Expected.data.eval (input n o p) = some (truth p) := rfl
  have null_ : Expr.eval (input n o p) (.unary .logicalNot Expected.data) = some (truth (!p)) := by
    rw [Expr.eval,pointer]
    cases p <;> rfl
  have size : Expected.words.eval (input n o p) = some (Renderer.Words.number n) := words
  rw [flag,Expected.failed,Expr.eval,size,null_]
  by_cases z : n.toNat = 0
  · simp [Renderer.Words.number,z,truth]
  · have nz : (n.toNat : Int) ≠ 0 := by omega
    simp [Renderer.Words.number,nz,z,truth_flag]

theorem length : unsigned (input n o p) Expected.n = some n.toNat := by
  have read : Expected.words.eval (input n o p) = some (Renderer.Words.number n) := words
  rw [unsigned,Expected.n,Expr.eval,read]
  simp [Vive.C.Scalar.converted,word_cast]

theorem index (h : Checked observe header) :
    unsigned (Vive.C.Scalar.Header.environment [("offset",⟨.u64,n.toNat⟩)]) h.library.index = some n.toNat := by
  rw [h.same]
  exact length (n := n) (o := false) (p := false)

theorem width : unsigned get Expected.width = some 8 := rfl

end ViveProofs.ABI.Mapped.Owners.Header
