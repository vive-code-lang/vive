-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeFilter.Frame

namespace ViveProofs.Libraries.Authored.DequeFilter.Cursor
open Vive.Core Reference Library Collection
variable (c : Cursor)
local notation "e" => c.input
local notation "s" => c.toScan

private theorem shift (a : (s).active) (g : (s).gap) :
    Plan.shift.result e = Mutation.return_ (s).keep.table := by
  change Mutation.Edit.shift.perform (value e Ring.Plan.row) (index e Plan.src) (.word (evaluate e Plan.dst))=_
  have pos : (evaluate e Plan.dst).toNat=(s).dst := c.write_ _
  have tab : value e Ring.Plan.row=(s).table := c.table _
  have src : index e Plan.src=(s).src := c.read_ _
  simp only [tab,src,Scan.table,Scan.result,Ring.Data.storage,Mutation.Edit.perform,pos,c.sound.live a,
    c.sound.vacant g,Option.join,(s).keeps_count a];rfl

private theorem retained (a : (s).active) :
    ∃ t : Term, Plan.keep.answer e=⟨true,[some t],[]⟩ ∧ value e t=(s).keep.role := by
  let i := Plan.after e Plan.src
  let j := Plan.after e Plan.dst
  have pos : index e i=(s).keep.src := c.advance _ _ _ (c.read_ _) a
  have dst : index e j=(s).keep.dst := by
    unfold Scan.dst;rw [Scan.keep_written]
    exact c.advance _ _ _ (c.write_ _) (Nat.lt_of_le_of_lt c.sound.order a)
  have out (t k) (row : value e t=(s).keep.table) (last : index e k=(s).keep.dst) :
      value e (Plan.role t i k (Plan.left-1))=(s).keep.role := by
    rw [role,row,pos,last,input,head,remaining c _ a];rfl
  have eq : Question.test e (.cmp .eq Plan.src Plan.dst) ↔ (s).src=(s).dst := by
    simp [Laws.eq,input]
  by_cases same : (s).src=(s).dst
  · have row : value e Ring.Plan.row=(s).keep.table := by
      rw [input,table]
      simp only [Scan.table,Scan.result,Ring.Data.storage,c.sound.same a same,(s).keeps_count a]
    have both : (s).keep.src=(s).keep.dst := by
      have ord := c.valid.injective a (Nat.lt_of_le_of_lt c.sound.order a) same
      unfold Scan.src Scan.dst; rw [Scan.keep_written]
      change c.ring.bucket (c.seen+1)=c.ring.bucket ((s).written+1);rw [ord]
    refine ⟨_,?_,out _ _ row (pos.trans both)⟩
    simp only [Plan.keep,Contract.answer,Adapter.Diagram.eval,zero,eq,same,a,not_true_eq_false,
      ↓reduceIte,Plan.advanced,success];rfl
  · have ok := c.shift a ((c.sound.moving a).mp same)
    have yes : Question.test e (.edit Plan.shift) := by change (Plan.shift.result e).ok=true;rw [ok];rfl
    have row : value e Plan.shift.revised=(s).keep.table := congrArg Mutation.Update.table ok
    refine ⟨_,?_,out _ _ row dst⟩
    simp only [Plan.keep,Contract.answer,Adapter.Diagram.eval,zero,eq,same,a,yes,not_true_eq_false,
      ↓reduceIte,Plan.advanced,success];rfl

theorem retains : Plan.keep.spec e=c.keep := by
  have before : value e Plan.scan=(s).role := c.old _
  by_cases a : (s).active
  · obtain ⟨t,hit,after_⟩ := c.retained a
    rw [Contract.spec,hit]
    simp only [Plan.keep,interpret,List.map_cons,Option.map,before,after_,keep,if_pos a];rfl
  · simp only [Plan.keep,Contract.spec,Contract.answer,refuse,Adapter.Diagram.eval,zero,a,not_false_eq_true,
      ↓reduceIte,interpret,List.map_cons,Option.map,before,keep];rfl

end ViveProofs.Libraries.Authored.DequeFilter.Cursor
