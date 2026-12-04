-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SparseOps
import ViveProofs.CoreSyntax.StorageOp.Args

/-! A destination ticket has the element type of the referenced
    arena and names its sole root. -/
namespace ViveProofs.CoreSyntax.StorageOp.Sparse
open Vive.Core (Ty)
open Vive.Core.Check (OperandScope)
open Header (bind_iff)
open SystemOp (Typed typed_iff)

def Ticket (s : OperandScope) (view ticket : String) (root claim : Nat) (t : Ty) :=
  Typed s view (.ref (.destinations t)) root ∧ Typed s ticket (.destination t) claim ∧
    (s.slot claim).exactRoot? = some (s.slot root).name

theorem destination_iff (s : OperandScope) :
    s.destination view ticket = .ok (i,j,t) ↔ Ticket s view ticket i j t := by
  unfold OperandScope.destination
  constructor
  · intro read
    obtain ⟨root,name,more⟩ := bind_iff.mp read
    split at more
    · rename_i type kind
      obtain ⟨slot,owned,more⟩ := bind_iff.mp more
      split at more
      · rename_i owner
        cases more
        exact ⟨⟨name,kind⟩,typed_iff.mp owned,eq_of_beq owner⟩
      · cases more
    · cases more
  · rintro ⟨⟨name,ty⟩,slot,owner⟩
    refine bind_iff.mpr ⟨_,name,?_⟩
    simp [ty,typed_iff.mpr slot,owner,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.StorageOp.Sparse
