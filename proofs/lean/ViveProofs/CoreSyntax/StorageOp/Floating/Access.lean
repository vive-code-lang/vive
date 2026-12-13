-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Scope

/-! A floating register has a declared IEEE precision. A
    conversion to that precision copies its encoding. -/
namespace ViveProofs.CoreSyntax.StorageOp.Floating
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed)
open Vive.IEEE (Precision)

theorem float_iff : (s : OperandScope).float n = .ok (i,p) ↔ Typed s n (.fp p) i := by
  constructor
  · intro ok
    obtain ⟨j,index,rest⟩ := Header.bind_iff.mp ok
    split at rest
    · cases rest; exact ⟨index,by assumption⟩
    · cases rest
  · rintro ⟨hit,eq⟩
    refine Header.bind_iff.mpr ⟨i,hit,?_⟩
    rw [eq]; rfl

def Convert (s : OperandScope) (dst : Precision) (target : Nat) (name : String) (out : Op) :=
  ∃ j src, Typed s name (.fp src) j ∧
    .scalar target (if dst == src then .copy j else .convert src dst j) = out

end ViveProofs.CoreSyntax.StorageOp.Floating
