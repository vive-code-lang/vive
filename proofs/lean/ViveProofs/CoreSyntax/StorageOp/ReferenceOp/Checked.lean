-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Inline
import ViveProofs.CoreSyntax.StorageOp.ReferenceOp.Meaning
import ViveProofs.CoreSyntax.StorageOp.ReferenceOp.Read
import ViveProofs.CoreSyntax.StorageOp.ReferenceOp.Borrow

/-! Resolve a borrowed place, projected value or cell transfer. -/
namespace ViveProofs.CoreSyntax.StorageOp.ReferenceOp
open Vive.Core
open Check (resolveOp)
open Header (bind_iff)
open SystemOp (typed_iff word_iff)

theorem checked_iff (h : Active referenceOps key) :
    resolveOp p s (key::args) = .ok op ↔ Meaning p.records s (key::args) op := by
  inline_cases Meaning via Meaning.match_1 with h on key
  all_goals try simp only [←read_iff (p := p),←borrow_iff (p := p),←field_iff (p := p),←cell_iff]
  all_goals try rfl
  all_goals simp only [Value,Move,LocalRef,Buffer.transfer_iff,Buffer.elem_iff,
    Args.one,Args.two,Args.three,bind_iff,ref_iff,typed_iff,word_iff,
    pure,Except.pure,Except.ok.injEq,exists_and_right,exists_and_left,SystemOp.Place]
  rfl

theorem tagged (h : Meaning rs s ws op) : Tagged referenceOps ws := by
  prove_tagged Meaning via Meaning.match_1 with h on ws

end ViveProofs.CoreSyntax.StorageOp.ReferenceOp
