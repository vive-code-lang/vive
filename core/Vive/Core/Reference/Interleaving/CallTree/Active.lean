-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler.FrameStep
import Vive.Core.Reference.Interleaving.CallTree.Observation
import Vive.Core.Reference.Interleaving.Protocol

/-! Read an actual scheduler activation without requiring the
    global frame checker. The projection includes successful
    dispatch, launch refusal, services and ordinary steps. -/
namespace Vive.Core.Reference.Interleaving.CallTree

open Machine (Frame Continuation)
open ParallelReturn (resumeCaller)
open Scheduler (Activation Task World)
open Vive.Memory (Interleave)
variable {d : Hosted.Driver σ} {o : Observe α}

variable {a : Activation} {w : World}
private theorem data (run : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) :
    ∃ xs, Edge o d p policy (.active a) w.memory h xs t v.memory h := by
  cases v
  cases Scheduler.frame_step run with
  | denied get =>
    obtain ⟨op,y,site,can⟩ := Scheduler.allocation_refusal get
    exact ⟨_,.execute site (.denied can) rfl rfl⟩
  | stop move => exact ⟨_,.stop move⟩
  | next move => exact ⟨_,.local_ move⟩

theorem active (run : Scheduler.active p cfg policy a w = .ok (t,v)) :
    ∃ xs, Edge o d p policy (.active a) w.memory h xs t v.memory h := by
  unfold Scheduler.active at run
  dsimp only at run
  split at run
  · rename_i site
    cases Hosted.bank_step run with
    | advance seen changed _ _ => exact ⟨_,.execute site (.scheduled seen changed) rfl rfl⟩
  · rename_i site
    cases Hosted.protocol_step run with
    | wait => exact ⟨_,.same⟩
    | advance seen => exact ⟨_,.execute site (.scheduled seen (.same (by simp))) rfl rfl⟩
  · rename_i site
    cases run
    exact ⟨_,.execute site (.scheduled .choice (.same (by simp))) rfl rfl⟩
  · rename_i site
    split at run
    · cases run
      exact ⟨_,.execute site (.denied rfl) rfl rfl⟩
    · obtain ⟨_,_,run⟩ := Result.bind_ok run
      obtain ⟨fork,loc,more⟩ := Result.bind_ok run
      obtain ⟨_,first,more⟩ := Result.bind_ok more
      obtain ⟨_,second,more⟩ := Result.bind_ok more
      obtain ⟨_,lp,putL⟩ := Result.bind_ok first
      obtain ⟨_,rp,putR⟩ := Result.bind_ok second
      cases putL; cases putR
      obtain ⟨⟨_,_⟩,_,resume⟩ := Result.bind_ok more
      cases resume
      exact ⟨_,.fork loc lp rp⟩
  · exact data run

theorem activity (event : Hosted.Activity d p cfg policy a w h t v k) :
    ∃ xs, Edge o d p policy (.active a) w.memory h xs t v.memory k := by
  cases event with
  | ordinary run => exact active run
  | waiting at_ pre found native reply => exact ⟨_,.waiting at_ pre found native reply⟩
  | returned at_ pre found native reply => exact ⟨_,.answer at_ pre found native reply⟩

end Vive.Core.Reference.Interleaving.CallTree
