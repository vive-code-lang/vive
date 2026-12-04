-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Program
import ViveProofs.Expressions.Progress.ReplayMachine
import ViveProofs.Expressions.Progress.ReplaySource

/-! A possible infinite execution on either side selects a single
    sequence of provider replies. Replaying the recorded choices
    produces a functional, possibly partial oracle. After applying deterministic
    equivalence, project the replay back to the original oracle. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
variable {enabled nominal : Bool} {policy : RunPolicy} {oracle : Provider.Oracle σ}

theorem may_iff (c : Lexical.Borrowed.Certificate p g name target denials enabled nominal format arbiter)
    (h : Lexical.SmallStep.Inputs c xs) (service : Lexical.Launch.supplies g arbiter (enabled → Lexical.HostFrame.conforms g oracle)) :
    Lexical.SmallStep.Diverges ((p.serial policy denials).on (.host enabled oracle arbiter)) name xs (mem,state) ↔
      ViveProofs.Divergence.Diverges g policy oracle (entry c.entry.proc xs mem state) := by
  have law (seq : Responses σ) :
      Lexical.SmallStep.Diverges ((p.serial policy denials).on (.host enabled (resolve oracle seq) arbiter)) name xs (mem,state,0) ↔
        ViveProofs.Divergence.Diverges g policy (resolve oracle seq) (entry c.entry.proc xs mem (state,0)) :=
    deterministic c h (resolve.valid service) resolve.functional
  exact Source.recorded.trans ((exists_congr law).trans (Physical.recorded (p := g) (policy := policy) (oracle := oracle) (root := entry c.entry.proc xs mem state)).symm)

end ViveProofs.Expressions.Progress
