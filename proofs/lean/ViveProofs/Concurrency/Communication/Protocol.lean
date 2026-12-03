-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Operators
import ViveProofs.Concurrency.Communication.Memory
import ViveProofs.Concurrency.Interference.Full.Calls

/-! Lift an enabled protocol square to exact equality of the two
    task updates and the shared world. Received words are installed
    at the real destination register before the next visit. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

open Authority (action resolve runtime event response)
open Waiting (blocks)
open Interference.Full (Commutes)
open Vive.Std (Operation)
export Vive.Core.Reference.Interleaving.Agreement (pair)

variable {a b : Activation} {w : World} {op : Operation}

theorem occurs (rows : a.held.1.1 = []) (site : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol op) y n)) :
    productive p cfg policy a w = .ok out ↔
      ∃ cmd ok held g, resolve a.frame.slots op = .ok cmd ∧
        runtime.prim cmd a.held w.protocols (event cfg) = some (.next ok held g) ∧ response a w op y n (.next ok held g) = out := by
  simp only [productive,Scheduler.active,hit site]
  constructor
  · intro ran
    split at ran
    · contradiction
    rename_i enabled
    obtain ⟨cmd,x,read,step,answer⟩ := (Authority.protocol_iff rows).mp ran
    cases x with
    | wait => simp [action,site,read,Except.toOption,blocks,step] at enabled
    | next => exact ⟨_,_,_,_,read,step,answer⟩
  · rintro ⟨cmd,ok,held,g,read,step,answer⟩
    have moved := (Authority.protocol_iff rows).mpr ⟨cmd,_,read,step,answer⟩
    simpa [action,site,read,Except.toOption,blocks,step] using moved

theorem command_frame (ar : a.held.1.1 = [])
    (l : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol x) yl nl))
    (r : b.frame.proc.code[b.frame.pc]? = some ins) (ok : frameStep ins) :
    Commutes (productive p cfg policy) a b w := by
  intro u v n z first last
  obtain ⟨i,ix,iu,h,s,one,done⟩ := (occurs ar l).mp first
  cases done
  refine ⟨{z with protocols := h},?_,(occurs ar l).mpr ⟨i,ix,iu,h,s,?_,rfl⟩⟩
  · rw [frameStore r ok,last]
    rfl
  · rwa [retained r ok last]

theorem commands (ar : a.held.1.1 = []) (br : b.held.1.1 = [])
    (l : a.frame.proc.code[a.frame.pc]? = some (.step (.protocol x) yl nl))
    (r : b.frame.proc.code[b.frame.pc]? = some (.step (.protocol y) yr nr))
    (ok : Operators.pair w.protocols.2.1 a.held.2.1 b.held.2.1 (Typing.authority x) (Typing.authority y)) :
    Commutes (productive p cfg policy) a b w := by
  intro u v n z first last
  obtain ⟨i,ix,iu,h,s,one,done⟩ := (occurs ar l).mp first
  obtain ⟨j,jy,jv,k,t,two,more⟩ := (occurs br r).mp last
  have agree : Operators.pair w.protocols.2.1 a.held.2.1 b.held.2.1 i j := by
    simpa only [Operators.pair,Operators.normalized.resolved s,Operators.normalized.resolved t] using ok
  obtain ⟨g,next,back⟩ := Operators.pair.commutes agree one two
  cases done
  cases more
  exact ⟨{w with protocols := g},(occurs br r).mpr ⟨j,jy,jv,g,t,next,rfl⟩,(occurs ar l).mpr ⟨i,ix,iu,g,s,back,rfl⟩⟩

theorem local_action (pc : a.frame.proc.code[a.frame.pc]? = some i) (local_ : Interference.Full.isolated p i) :
    Interference.Full.Free (productive p cfg policy) a := by
  have not_ : action cfg a = none := by
    simp only [action,pc]
    split <;> try rfl
    rename_i eq; cases eq; contradiction
  have same : ∀ w, productive p cfg policy a w = Scheduler.active p cfg policy a w := by
    intro w; simp [productive,not_,blocks]
  intro w t v ran new
  rw [same] at ran ⊢
  exact Interference.Full.isolated.free (by simpa [Interference.accepts,Confluence.thread,pc] using local_) ran new

private theorem together (ar : a.held.1.1 = [])
    (l : a.frame.proc.code[a.frame.pc]? = some x) (r : b.frame.proc.code[b.frame.pc]? = some y)
    (ok : Agreement.along x y) : Commutes (productive p cfg policy) a b w := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
  split at left
  · exact command_frame ar l r right
  · contradiction

theorem pair.commutes (ar : a.held.1.1 = []) (br : b.held.1.1 = [])
    (l : a.frame.proc.code[a.frame.pc]? = some x) (r : b.frame.proc.code[b.frame.pc]? = some y)
    (ok : pair p w.protocols.2.1 a.held.2.1 b.held.2.1 x y) :
    Commutes (productive p cfg policy) a b w := by
  rcases Bool.or_eq_true_iff.mp ok with same | ok
  · rcases Bool.or_eq_true_iff.mp same with first | last
    · exact together ar l r first
    · exact Interference.Full.Commutes.symm (together br r l last)
  rcases Bool.or_eq_true_iff.mp ok with left | right
  · rcases Bool.or_eq_true_iff.mp left with il | ir
    · exact Interference.Full.Free.commutes (local_action l il)
    · exact Interference.Full.Commutes.symm (Interference.Full.Free.commutes (local_action r ir))
  · split at right
    · exact commands ar br l r right
    · contradiction

end ViveProofs.Concurrency.Communication
