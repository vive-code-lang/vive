-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Decisions.Frame
import ViveProofs.Concurrency.Decisions.Visits

namespace ViveProofs.Concurrency.Decisions
open Vive.Core Reference
open Scheduler (Task World)

private instance : Inhabited Question := ⟨.fixed⟩
private instance : Inhabited RunPolicy := ⟨{}⟩

abbrev Choice := ChoiceFor (fun (q : Question) (p : RunPolicy) => q.answer p)

private def worker (g : Checked) (cfg : Vive.Runtime.Service.RunOptions) : Scheduler.Activation → World → Choice (Result (Task × World)) := fun a w =>
  ⟨question a.frame w.memory,fun p => Scheduler.active g cfg p a w,fun h => active h⟩

def choices (g : Checked) (cfg : Vive.Runtime.Service.RunOptions) (t : Task) (w : World) := visits (worker g cfg) w t

theorem covers (g : Checked) (cfg : Vive.Runtime.Service.RunOptions) (t : Task) (w : World) (i : Nat) :
    ∃ k ∈ choices g cfg t w, ∀ p, Scheduler.step g cfg p i w t = k.take p := visits_cover (worker g cfg) w t i

end ViveProofs.Concurrency.Decisions
