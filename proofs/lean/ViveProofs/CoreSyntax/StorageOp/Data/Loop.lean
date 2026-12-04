-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Scope

/-! A record transfer checks each assigned position against
    the corresponding field in the concrete declaration. -/
namespace ViveProofs.CoreSyntax.StorageOp.Data
open Vive.Core
open Check (OperandScope expectTy)

private theorem checks (s : OperandScope) (xs : List (Nat × Field)) :
    (forIn xs () (fun (i,f) _ => do expectTy (s.slot i) f.ty; return .yield ()) : Result Unit) = .ok () ↔
      ∀ p ∈ xs, (s.slot p.1).ty = p.2.ty := by
  induction xs with
  | nil => simp [pure,Except.pure]
  | cons pair xs ih =>
    rcases pair with ⟨i,f⟩
    rw [List.forIn_cons]
    cases e : expectTy (s.slot i) f.ty <;> simp [e,bind,Except.bind,pure,Except.pure,←SystemOp.expected]
    simpa [bind,Except.bind,pure,Except.pure,←SystemOp.expected] using ih

theorem check_iff (s : OperandScope) (xs : List (Nat × Field)) (ids : List Nat) :
    (do
      for (i,f) in xs do expectTy (s.slot i) f.ty
      return ids) = .ok out ↔ (∀ p ∈ xs, (s.slot p.1).ty = p.2.ty) ∧ ids = out := by
  rw [←checks]
  change ((forIn xs () (fun (i,f) _ => do expectTy (s.slot i) f.ty; return .yield ()) : Result Unit) >>= fun _ => .ok ids) = _ ↔ _
  cases (forIn xs () (fun (i,f) _ => do expectTy (s.slot i) f.ty; return .yield ()) : Result Unit) <;> simp [bind,Except.bind]

end ViveProofs.CoreSyntax.StorageOp.Data
