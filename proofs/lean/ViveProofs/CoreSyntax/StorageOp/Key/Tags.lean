-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Key.Meaning
import ViveProofs.CoreSyntax.StorageOp.Cases
import ViveProofs.CoreSyntax.StorageOp.Deferred

/-! A structural operation uses a key opcode. -/
namespace ViveProofs.CoreSyntax.StorageOp.Key

theorem tagged (h : Meaning rs s ws op) : ∃ k args, ws = k::args ∧ k ∈ keyTags := by
  prove_tagged Meaning with h on ws

end ViveProofs.CoreSyntax.StorageOp.Key
