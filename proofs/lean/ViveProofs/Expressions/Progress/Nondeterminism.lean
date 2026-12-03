-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Program
import ViveProofs.Expressions.Progress.ReplayMachine
import ViveProofs.Expressions.Progress.ReplaySource

/-! A possible infinite execution on either side selects a single
    sequence of provider replies. Its deterministic replay still
    admits a reply on each valid input. After applying deterministic
    equivalence, project the replay back to the original oracle. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
variable {nominal : Bool} {policy : RunPolicy} {oracle : Provider.Oracle σ}

theorem may_iff (c : Lexical.Borrowed.Certificate p g name target denials true nominal format)
    (h : Lexical.SmallStep.Inputs c xs) (service : Supplier g true oracle) (w : Worker g target) :
    Lexical.SmallStep.Diverges ((p.serial policy denials).on (.host true oracle)) name xs (mem,state) ↔
      ViveProofs.Divergence.Diverges g policy oracle (entry c.entry.proc xs mem state) := by
  have law (seq : Responses σ) :
      Lexical.SmallStep.Diverges ((p.serial policy denials).on (.host true (resolve oracle seq))) name xs (mem,state,0) ↔
        ViveProofs.Divergence.Diverges g policy (resolve oracle seq) (entry c.entry.proc xs mem (state,0)) :=
    deterministic c h (resolve.supplier service) w resolve.functional
  exact Source.recorded.trans ((exists_congr law).trans (Physical.recorded (p := g) (policy := policy) (oracle := oracle) (root := entry c.entry.proc xs mem state)).symm)

end ViveProofs.Expressions.Progress
