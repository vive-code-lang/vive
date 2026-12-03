-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Calls

/-! Preserve a parent slot through ordinary commands and calls. A
    window restores its saved parent. A whole-view call can also keep
    the slot if the worker preserves its corresponding formal. -/

namespace Vive.Compiler.Correspondence.Iteration.Cells
open Core Reference Frame Frame.Order

def constant (q : CheckedProc) (slot : Nat) :=
  q.code.all fun instr => (instructionOp instr).all (Homes.stable · slot)

private theorem fixed (all : constant q slot) (ran : Order.Actual g q policy start pc out events) :
    out[slot]? = start[slot]? := by
  induction ran with
  | start => rfl
  | jump _ _ ih => exact ih
  | act _ site step ih =>
    obtain ⟨inside,op⟩ := Array.getElem?_eq_some_iff.mp site
    have h := Array.all_eq_true.mp all _ inside
    rw [op] at h
    exact (stable step h).trans ih
  | localTransfer _ bad => contradiction

private theorem workerKeeps (found : g.findProc? name = some q) (local_ : q.decl.nativeLeaf = none)
    (reply : Reply g policy (invocation before name ts args ws) ok out)
    (called : args[pos]? = some slot) (kept : constant q pos) : out[pos]! = before[slot]! := by
  obtain ⟨values,_,_,_,end_,prep,hist,_,rfl⟩ := reply.worker found local_
  change prepareCall before args ws = .ok (some (values,_)) at prep
  have original : pos < values.size := (prepare_size prep).symm ▸ (List.getElem?_eq_some_iff.mp called).1
  have bound : pos < end_.size := by rw [hist.frame_size,entrySlots,Array.size_append]; omega
  obtain ⟨_,path⟩ := traced hist
  have held := fixed kept path
  rw [entrySlots,Array.getElem?_append_left original] at held
  obtain ⟨prior,same⟩ := prepare_projection prep (List.mem_zipIdx_iff_getElem?.mpr called)
  apply Provider.restored _ _ _ bound _ same
  exact prior.imp_left (fun caller => by rw [CallInventory.value_eq_join,held,caller]; rfl)

def retains (graph : Checked) (root : Nat) (op : Op) : Bool :=
  Homes.stable op root || match op with
  | .call name _ args ws => (graph.findProc? name).any fun proc =>
    proc.decl.nativeLeaf.isNone && args.zipIdx.any fun (slot,pos) =>
      slot == root && !(args.drop (pos+1)).contains root &&
        (ws.any (·.position == pos) || constant proc pos)
  | _ => false

theorem retained (rule : retains graph root op) (step : Performs graph d policy s op sample ok t)
    (fit : root < s.size) : t[root]? = s[root]? := by
  obtain plain|special := Bool.or_eq_true_iff.mp rule
  · exact stable step plain
  split at special
  case h_1 name types args ws =>
    cases found : graph.findProc? name with
    | none => rw [found] at special; contradiction
    | some q =>
      simp only [found,Option.any_some,Bool.and_eq_true,Option.isNone_iff_eq_none,List.any_eq_true] at special
      obtain ⟨local_,⟨slot,j⟩,at_,receiver⟩ := special
      simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
        Bool.or_eq_true,List.any_eq_true] at receiver
      obtain ⟨⟨rfl,last⟩,where_⟩ := receiver
      simp at last
      have arg := List.mem_zipIdx_iff_getElem?.mp at_
      rcases where_ with ⟨w,inside,rfl⟩ | kept
      · exact step.parent found local_ inside arg last fit
      cases step with
      | primitive raw | denied raw => contradiction
      | scheduled event => cases event
      | declined _ => rfl
      | returned reply => exact restored_slot arg last fit (workerKeeps found local_ reply arg kept)
  case h_2 => contradiction

end Vive.Compiler.Correspondence.Iteration.Cells
