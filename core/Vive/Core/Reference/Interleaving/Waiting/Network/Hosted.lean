-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Network.Visit

/-! A native reply follows its declared branch. A provider delay
    preserves the public control and service state. -/
namespace Vive.Core.Reference.Interleaving.Waiting.Network
open Scheduler (World Activation)
open Authority (Plan Ready action)

variable {p : Checked} {plan : Plan p} {id : Nat} {driver : Hosted.Driver σ} {host : σ}

def Suspends (driver : Hosted.Driver σ) :=
  ∃ decl args mem host after, driver decl args mem host = .ok (none,after)

private theorem activity {w : World} {a : Activation} (live : Ready plan id w.protocols d q (.active a))
    (ran : Hosted.Activity driver p cfg policy a w host t v after) :
    Motion p (Suspends driver ∨ blocks w.protocols (action cfg a)) (.active a) w.protocols t v.protocols := by
  cases ran with
  | ordinary step => exact ordinaryVisit live step
  | waiting _ _ _ _ waited => exact .inr ⟨.inl ⟨_,_,_,_,_,waited⟩,rfl,rfl⟩
  | @returned name _ _ _ _ _ _ _ _ _ out _ site _ resolved native _ =>
    cases live with | active _ point =>
    refine .inl (runEdges point.member ?_)
    rw [hit site]
    simp only [edges,Authority.find_proc resolved,Option.any_some,native,Option.isSome_some,if_true]
    apply List.mem_append_left
    apply List.mem_append_right
    cases ok : out.ok <;> simp [ordinary,cursor,Provider.resume,ok]

private theorem selects :
    Observes plan id cfg (Suspends driver) (fun x : World × σ => x.1.protocols) (Hosted.select driver p cfg policy permit) := by
  rintro a ⟨w,h⟩ d q t ⟨v,after⟩ live move
  unfold Hosted.select at move
  have either {test : Bool} {l r x : Result (Scheduler.Task × World × σ)}
      (ok : (if test then l else r) = x) : l = x ∨ r = x := by
    split at ok <;> first | exact .inl ok | exact .inr ok
  rcases either move with ran | ran
  · cases step : Scheduler.active p cfg {policy with admitParallel := false} a w <;> simp [step,Except.map] at ran
    obtain ⟨eq,next,_⟩ := ran
    rw [←eq,←next]
    exact ordinaryVisit live step
  · unfold Hosted.advance at ran
    cases step : Hosted.observe driver p cfg policy a w h <;> simp [step,Except.map] at ran
    rename_i result
    obtain ⟨_,act⟩ := result
    cases ran
    exact activity live act

theorem hosted {w : World × σ} (ready : Ready plan id w.1.protocols d q t) (live : ongoing t)
    (ran : Hosted.step driver p cfg policy tick w t allow = .ok (u,v)) :
    Motion p (Suspends driver ∨ blocked cfg w.1.protocols t tick) t w.1.protocols u v.1.protocols :=
  visit (store := fun x : World × σ => x.1.protocols) selects ready live ran

end Vive.Core.Reference.Interleaving.Waiting.Network
