-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Selected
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
      ViveProofs.Divergence.Diverges g policy oracle (entry c.entry.proc xs mem state) :=
  History.Source.all.trans ((exists_congr fun _ => History.selected c h service).trans
    (History.Physical.all (v := entry c.entry.proc xs mem state)).symm)

end ViveProofs.Expressions.Progress

