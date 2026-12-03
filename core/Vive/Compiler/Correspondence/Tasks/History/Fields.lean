-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Gate

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Scheduler (Activation)
open Reply (Path Reports Frames Atom Edge Projection standing)
open Partition (Gate view)

variable {a : Activation}

theorem Part.follow (s : Path a.frame.proc tag ports result pc row len)
    (env : Tracks (Atom.get values) row slots)
    (h : Part p path log (.active (resumed a hs bs pc slots)) finish) :
    ∃ last out, Part p path log (.active (resumed a hs bs last out)) finish ∧
      a.frame.proc.code[last]? = some (.ret tag) ∧ out.size = slots.size ∧ Reports values ports result out := by
  induction s generalizing slots with
  | done hit writes => exact ⟨_,_,h,hit,rfl,writes.report env⟩
  | @write pc y _ _ dst k _ at_ _ ih =>
    have set_ := h.compute (flag := true) (out := slots.set! dst (Library.word k)) (op := .set dst (.lit k))
      .set at_ (fun _ _ => rfl)
    obtain ⟨last,out,more,done,count,results⟩ := ih (env.put dst (.word k)) set_
    exact ⟨last,out,more,done,by simpa using count,results⟩

def collected (d : Activation) (site : Parallel.Site) (edge : Edge) (values : Frames) :=
  Reply.reassembled values site (edge.caller d site).frame.slots edge

def landed (d : Activation) (site : Parallel.Site) (edge : Edge) (values : Frames)
    (hs : Standard.Local) (bs : Array System.Row) := resumed d hs bs (edge.pc site) (collected d site edge values)

variable {rest : Slots} {gate : Gate p a.frame.proc dir rest.size} {layout : Reply.Layout} {edge : Edge}

/-- Follow a selected return in the projected history, including
    interleaved steps by other workers between footer instructions. -/
theorem Part.project (x : Projection gate layout)
    (h : Part p path log (.active (landed (standing gate a base pivot bank) gate.site edge values hs bs)) finish) :
    ∃ u v out, Part p path log (.active (resumed a u v 4 out)) finish ∧
      Reports values (layout.ports (rest.size+2)) (layout.expected edge) out ∧ out[0]? = some (view base) := by
  let d := standing gate a base pivot bank
  have count : (edge.caller d gate.site).frame.slots.size = Reply.width gate.dispatch.proc := by
    rw [Reply.Edge.size]
    change (entrySlots gate.dispatch.proc (Partition.sent dir base pivot rest)).size = _
    simp [entrySlots,Partition.sent,Reply.width,x.arity]; omega
  have len : (collected d gate.site edge values).size = Reply.width gate.dispatch.proc := by
    cases edge <;> simp [collected,Reply.reassembled,restoreArgs_size,count]
  obtain ⟨last,out,more,done,size,writes⟩ := Part.follow (a := d) (x.replies.footer edge).property
    (Reply.assembled (v := values) count) h
  have two : 2 ≤ out.size := by
    change out.size = (collected d gate.site edge values).size at size
    rw [size,len,Reply.width,x.arity]
    omega
  obtain ⟨u,v,part⟩ := Part.resume (call := Partition.helperCall a base pivot rest) more done
  exact ⟨u,v,_,part,x.relay.restore writes two⟩

end Vive.Compiler.Correspondence.Tasks.History
