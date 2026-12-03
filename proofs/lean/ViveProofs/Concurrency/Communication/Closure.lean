-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Closure.Pairs

/-! # Equal-length resolution with channel I/O disabled

    At a reachable fork, the usual one-step square or the
    two-step send-and-close resolution suffices. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

namespace Closure
open Authority (Store runtime event)
open Vive.Channel (Queue Side)
open Vive.Runtime.Service (RunOptions)

open Agreement.Closure (resolves)
open Interference (Source)
open FrameOccupancy.Composition (Inputs)
open Vive.Compiler.Correspondence.Scheduling (phase)

private theorem square {c : Source} (one : Edge c (t,w) (u,n)) (two : Edge c (t,w) (v,z))
    (ok : Interference.Full.Independent (source c) w t) (left : Interference.Full.Safe u) (right : Interference.Full.Safe v) :
    Meeting c (u,n) (v,z) := by
  have l := reached one
  have r := reached two
  obtain ⟨_,_,i,step⟩ := one
  obtain ⟨_,_,j,more⟩ := two
  rcases Interference.Full.diamond step more ok left right with ⟨rfl,rfl⟩ | ⟨a,b,t,w,h,k⟩
  · exact Meeting.same _
  · exact ⟨1,(t,w),.next ⟨l,a,j,h⟩ .stop,.next ⟨r,b,i,k⟩ .stop⟩

theorem balanced {cfg : RunOptions} (cert : Communication.Plan src p name)
    (disabled : cert.network.states.all (resolves p)) (io : cfg.channelIO = false)
    (typed : Inputs p.records cert.scope.proc.decl args) :
    Balanced (Edge (Source.entry p cfg policy cert.scope.proc args m)) := by
  rintro ⟨t,w⟩ ⟨u,n⟩ ⟨v,z⟩ l r
  have s := cert.snapshot typed l.1
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp disabled _ s.here) with yes | cut
  · exact square l r (independent yes s.active)
      (cert.snapshot typed (reached l)).safe (cert.snapshot typed (reached r)).safe
  · exact Fits.meeting (fits io cut s.active) l r

end Closure

end ViveProofs.Concurrency.Communication
