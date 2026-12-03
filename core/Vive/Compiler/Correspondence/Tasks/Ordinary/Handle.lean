-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Ordinary.Collect
import Vive.Compiler.Correspondence.Tasks.History.Result

namespace Vive.Compiler.Correspondence.Tasks.Ordinary
open Core Reference

open History (Stamp Returned Part Coded resumed landed collected)
open Reply (Buffer Frames Outcome Edge Atom)
open Observe (Published)
open Scheduler (Activation)
open Library (word)

def Handled (q : CheckedProc) (pc : Nat) (values outputs : List Nat) (words : List UInt64)
    (p : Checked) (path : List Scheduling.Side) (log : List Stamp) (finish : Returned) : Outcome → Prop
  | .declined => finish.ok = true ∧ Published finish.slots outputs words
  | .refused => finish.ok = false
  | .values data => ∃ a, a.frame.proc = q ∧ a.stack = [] ∧ a.frame.pc = pc ∧
      Reply.fields a.frame.slots values = data ∧ Part p path log (.active a) finish

variable {a : Activation}

private theorem publishes (e : ErrorExit a.frame.proc pc outputs words)
    (empty : a.stack = []) (size : slots.size = Reply.width a.frame.proc)
    (h : Part p path log (.active (resumed a hs bs pc slots)) finish) :
    finish.ok = true ∧ Published finish.slots outputs words := by
  obtain ⟨_,out,part,done,_,fields⟩ := Part.follow e.property (Observe.seeded size) h
  obtain ⟨ok,same⟩ := part.terminal empty done
  change finish.slots = out at same
  refine ⟨ok,?_⟩
  rw [same]
  simpa [Reply.Reports,Atom.get,Function.comp_def,Published] using fields

private theorem take (m : Receive a.frame.proc outputs words pc status)
    (empty : a.stack = []) (size : slots.size = Reply.width a.frame.proc)
    (codes : Coded ⟨status,values⟩ slots)
    (h : Part p path log (.active (resumed a hs bs pc slots)) finish) :
    Handled a.frame.proc m.success values outputs words p path log finish
      (Buffer.outcome ⟨status,values⟩ true slots) := by
  cases m with
  | direct => exact ⟨resumed a hs bs pc slots,rfl,empty,rfl,rfl,h⟩
  | @inherited i st =>
    obtain ⟨code,flag⟩ := codes i rfl
    have zero := History.compare h st.zero flag
    have value : slots[i]! = word code := by
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,flag]
    change Handled _ _ _ _ _ _ _ _ _ (Reply.classify slots[i]! _)
    rw [value]
    by_cases c : code = 0
    · simp [c,Reply.classify,word] at zero ⊢
      exact ⟨resumed a hs bs st.success slots,rfl,empty,rfl,rfl,zero⟩
    · simp [c,Reply.classify,word] at zero ⊢
      have four := History.compare zero st.four flag
      by_cases d : code = 4 <;> simp [d] at four ⊢
      · exact publishes st.error_ empty size four
      · exact (four.terminal empty st.refused).1

variable {buf : Buffer} {sig : Reply.Signature} {frames : Frames} {edge : Edge}

theorem Branches.handles (m : Branches a.frame.proc site (buf.layout sig) outputs words)
    (codes : edge = .joined true true → Coded buf frames.left)
    (empty : a.stack = []) (size : a.frame.slots.size = Reply.width a.frame.proc)
    (h : Part p path log (.active (landed a site edge frames hs bs)) finish) :
    Handled a.frame.proc m.both.success (delivered site (buf.layout sig)).payload outputs words p path log finish
      (edge.outcome buf sig frames) := by
  cases edge with
  | denied => exact publishes m.error_ empty size h
  | joined l r =>
    cases l <;> cases r
    · exact (h.terminal empty m.neither).1
    · rw [Edge.outcome,Buffer.outcome,if_neg (by decide),Reply.refused_left]
      exact (h.terminal empty m.right).1
    · rw [Edge.outcome,show sig.buffer.outcome false frames.right = .refused from rfl,Reply.refused_right]
      exact (h.terminal empty m.left).1
    · let slots := collected a site (.joined true true) frames
      have count : ((Edge.joined true true).caller a site).frame.slots.size = Reply.width a.frame.proc := by
        rw [Edge.size,size]
      have width : slots.size = Reply.width a.frame.proc := by
        simp [slots,collected,Reply.reassembled,restoreArgs_size,count]
      obtain ⟨mark,value⟩ := transfer m.copies (Reply.assembled count) (codes rfl)
      rw [←value]
      exact take m.both empty width mark h

end Vive.Compiler.Correspondence.Tasks.Ordinary
