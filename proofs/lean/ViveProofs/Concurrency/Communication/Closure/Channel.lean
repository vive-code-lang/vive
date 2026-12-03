-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Agreement.Closure
import ViveProofs.Concurrency.Communication.Protocol

/-! # Scheduling a send with I/O disabled

    An open receiver yields an I/O error, and a closed receiver
    yields a peer-closed result. Both follow the refusal edge.
    Closing the sender clears that status difference. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

namespace Closure
open Authority (Store runtime event)
open Vive.Channel (Queue Side)
open Vive.Runtime.Service (RunOptions)

def queue (w : World) := w.protocols.1.2
def box (a : Activation) := a.held.1.2

def after (a : Activation) (pc : Nat) (ch : Vive.Channel.Local) :=
  {a with frame := {a.frame with pc}, held := (([],ch),a.held.2)}

def ending (a : Activation) (pc : Nat) (side : Side) :=
  after a pc {box a with owned := (box a).owned.drop side, status := .ok}

def close (w : World) (side : Side) :=
  {w with protocols := ((w.protocols.1.1,(queue w).close side),w.protocols.2)}

def refused (a : Activation) (pc : Nat) (w : World) :=
  after a pc {box a with status := if (queue w).ends.rx then .ioError else .peerClosed}

private theorem chan {x : Vive.Standard.Local} {g : Store} {op : Vive.Channel.Op} {cfg : RunOptions} :
    runtime.prim (.inl (.channel op)) x g (event cfg) = some (.next ok y h) ↔
      ∃ s t, Vive.Channel.raw 1 op x.1.2 g.1.2 cfg.channelIO = some (.next ok s t) ∧
        y = ((x.1.1,s),x.2) ∧ h = ((g.1.1,t),g.2) := by
  constructor
  · intro got
    obtain ⟨one,local_,global⟩ := Waiting.Network.left got
    change (Vive.Link.runtime Vive.System.runtime (Vive.Channel.runtime 1)).prim (.inr op) x.1 g.1 (event cfg).1 =
      some (.next ok y.1 h.1) at one
    obtain ⟨two,l,r⟩ := Waiting.Network.right one
    exact ⟨_,_,two,Prod.ext (Prod.ext l rfl) local_,Prod.ext (Prod.ext r rfl) global⟩
  · rintro ⟨s,t,ran,rfl,rfl⟩
    change ((Vive.Channel.raw 1 op x.1.2 g.1.2 cfg.channelIO).map _).map _ = _
    rw [ran]; rfl

variable {p : Checked} {cfg : RunOptions} {w : World} {a : Activation}

private theorem refusal {x : Vive.Channel.Local} {q : Queue} :
    Vive.Channel.raw 1 (.send block v) x q false = some (.next ok s h) ↔
      (x.owned.tx && q.ends.tx) ∧ ok = false ∧ s = {x with status := if q.ends.rx then .ioError else .peerClosed} ∧ h = q := by
  cases rx : q.ends.rx <;> simp [Vive.Channel.raw,rx] <;> intros <;> exact and_congr eq_comm eq_comm

theorem send (io : cfg.channelIO = false) (rows : a.held.1.1 = [])
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol (.sendWord block i)) y n)) :
    productive p cfg policy a w = .ok out ↔
      (readArg a.frame.slots (.reg i)).isOk ∧ ((box a).owned.tx && (queue w).ends.tx) ∧
        out = (.active (refused a n w),w) := by
  rw [occurs rows site]
  constructor
  · rintro ⟨_,_,_,_,read,step,done_⟩
    obtain ⟨v,word,rfl_⟩ := Result.bind_ok read
    change readArg a.frame.slots (.reg i) = .ok v at word
    cases rfl_
    obtain ⟨_,_,move,rfl,rfl⟩ := chan.mp step
    rw [io] at move
    obtain ⟨ok,rfl,rfl,rfl⟩ := refusal.mp move
    refine ⟨?_,ok,done_.symm⟩
    rw [word]; rfl
  · rintro ⟨yes,valid,rfl⟩
    cases read : readArg a.frame.slots (.reg i) <;> simp only [read] at yes
    · contradiction
    rename_i v
    have op : Authority.resolve a.frame.slots (.sendWord block i) = .ok (.inl (.channel (.send block (.word v)))) := by
      simp [Authority.resolve,read]; rfl
    have step := (refusal (block := block) (v := .word v) (x := box a) (q := queue w)).mpr ⟨valid,rfl,rfl,rfl⟩
    refine ⟨_,false,_,_,op,chan.mpr ⟨_,_,?_,rfl,rfl⟩,rfl⟩
    rw [io]
    exact step

private theorem closed {x : Vive.Channel.Local} {q : Queue} :
    Vive.Channel.raw 1 (.close side) x q io = some (.next ok s h) ↔
      (x.owned.has side && q.ends.has side) ∧ ok = true ∧
        s = {x with owned := x.owned.drop side, status := .ok} ∧ h = q.close side := by
  simp [Vive.Channel.raw]
  intros
  exact and_congr eq_comm eq_comm

theorem endPoint (rows : a.held.1.1 = [])
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol (.channel (.close side))) y n)) :
    productive p cfg policy a w = .ok out ↔
      ((box a).owned.has side && (queue w).ends.has side) ∧ out = (.active (ending a y side), close w side) := by
  rw [occurs rows site]
  constructor
  · rintro ⟨_,_,_,_,read,step,done_⟩
    cases read
    obtain ⟨_,_,move,rfl,rfl⟩ := chan.mp step
    obtain ⟨ok,rfl,rfl,rfl⟩ := closed.mp move
    exact ⟨ok,done_.symm⟩
  · rintro ⟨hit,rfl⟩
    have next := (closed (x := box a) (q := queue w) (io := cfg.channelIO)).mpr ⟨hit,rfl,rfl,rfl⟩
    exact ⟨_,_,_,_,rfl,chan.mpr ⟨_,_,next,rfl,rfl⟩,rfl⟩

end Closure



end ViveProofs.Concurrency.Communication
