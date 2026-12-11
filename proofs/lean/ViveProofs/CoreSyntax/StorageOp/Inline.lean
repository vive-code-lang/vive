-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Active

/-! Match a selected reader to its independent meaning by splitting
    opcodes and operands together. -/
namespace ViveProofs.CoreSyntax.StorageOp

def Tagged (c : Section) (ws : List String) := ∃ key args, ws = key::args ∧ Active c key

theorem malformed_iff : Vive.Core.Check.malformedInstruction ws = .ok op ↔ False :=
  iff_false_intro (by intro h; cases h)

macro "inline_cases " hyp:ident " on " k:ident : tactic =>
  `(tactic|
    (rw [Active.ordinary $hyp]
     simp only [Vive.Core.Check.resolveOrdinaryOp, List.headD_cons, Active.group $hyp (by simp [sections, moreOps]),
       wordOps, dataOps, byteOps, arrayOps, referenceOps, bufferOps]
     select_cases $k
     all_goals try simp only [Deferred.key_refused (Active.excluded $hyp),
       Deferred.word_refused (Active.excluded $hyp), malformed_iff]))

end ViveProofs.CoreSyntax.StorageOp
