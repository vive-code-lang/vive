-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Locate

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Provider.Replay (Request request?)
open Interference (Member eachGate)
variable {a : Activation}

/-- If a selected worker can submit a native call, its
    session has already finished every outstanding join. -/
theorem outside.root (ok : outside p) (tree : Hosted.Visits src p names policy q args t)
    (hit : pick i t = some a) (q_ : Request p a.frame) : t = .active a := by
  cases tree with
  | active => cases Option.some.inj hit; rfl
  | done => cases hit
  | joining live site lf rf l r =>
    obtain ⟨lo,ro⟩ := Bool.and_eq_true_iff.mp (eachGate.lookup ok live.site.known site)
    rcases List.mem_append.mp (pick_mem hit) with h | h
    · exact ((beyond lo q_).1 (Member.leaves l ⟨_,.root List.mem_cons_self,lf⟩ _ h)).elim
    · exact ((beyond ro q_).1 (Member.leaves r ⟨_,.root List.mem_cons_self,rf⟩ _ h)).elim

end ViveProofs.Scheduling.Admission.Dynamic.External
