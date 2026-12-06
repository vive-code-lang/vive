-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Inline
import ViveProofs.CoreSyntax.StorageOp.Bytes.Meaning
import ViveProofs.CoreSyntax.StorageOp.Bytes.Descriptors

/-! Acceptance of every direct byte, span and owner operand list. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bytes
open Vive.Core
open Check (resolveOp)
open Header (bind_iff)
open SystemOp (typed_iff word_iff)

theorem checked_iff (h : Active byteOps key) :
    resolveOp p s (key::args) = .ok op ↔ Meaning s (key::args) op := by
  inline_cases Meaning via Meaning.match_1 with h on key
  all_goals first | rw [←window_iff (p := p)] | rw [←span_iff (p := p)] | skip
  all_goals try rfl
  all_goals try simp only [Args.two,Args.three,Args.four,←view_iff,←editable_iff]
  all_goals simp only [bind_iff,typed_iff,word_iff,Physical.Bytes.layout_iff,LayoutName,
    pure,Except.pure,Except.ok.injEq,exists_and_left,exists_and_right,Types.each_iff]

theorem tagged (h : Meaning s ws op) : Tagged byteOps ws := by
  prove_tagged Meaning via Meaning.match_1 with h on ws

end ViveProofs.CoreSyntax.StorageOp.Bytes
