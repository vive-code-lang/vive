-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Behavior
import Vive.C.Sync.Native.Behavior

/-! Compare the complete sets of terminating observations. Source executions use the actual hosted driver, instruction priorities and launch admissions. C executions use the parsed worker, allocation choices and primitive priorities. Both range over exactly the sequences allowed by the same handshake. -/
namespace Vive.C.Sync.Source

open Core.Reference Interleaving
open Segments (span Clock)
open Scheduler (World Activation)
open Runtime (Installed Choices State driver)
open Native (Recipe Keys notes Fresh)
open Joined (Config)
variable {p : Core.Checked} {proc : Ref p} {x : Input} {c : Config} {lib : Installed text} {e : Choices}
  {w : World} {h : State} {cfg : Segments.Options} {admit : Permit}

variable {name : String} {q : Core.CheckedProc}

theorem Checked.worker (src : Joined.Certificate p q) (source : Checked p q name src.config src.seed)
    (target : Native.Plan code sym src.config src.seed) (lib : Installed text) :
    Behavior lib p q cfg mem h val xs table ↔ Native.Returned code sym text h.words val xs table := by
  rw [source.behaviors src,target.behaviors lib.atom src.enabled]

theorem Checked.equivalent (target : Native.Binding p q unit entry sym)
    (source : Checked p q name target.source.config target.source.seed) (lib : Installed text) :
    Behavior lib p q cfg mem h val xs table ↔ Native.Behavior unit entry text old h.words val xs table := by
  rw [source.behaviors target.source,target.behaviors lib.atom]

theorem Checked.fair (source : Checked p q name c seed) (valid : c.active seed) (alloc : Admissible lib e h seed)
    (fair_ : Fair clk) :
    ∃ n val xs, Joined.Result c seed xs val ∧
      Receipt lib e p cfg policy (Execution.start q #[none] banks) w h (span clk 0 n) admit val xs h.words := by
  obtain ⟨n,v,xs,order,done_⟩ := source.plan.fair (cfg := cfg) (policy := policy) (banks := banks)
    (w := w) (admit := admit) valid alloc fair_ 0
  unfold ResultAt startAt at done_
  rw [source.selected] at done_
  exact ⟨n,v,xs,order,done_⟩

end Vive.C.Sync.Source
