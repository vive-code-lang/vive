-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeFilter.Frame

namespace ViveProofs.Libraries.Authored.DequeFilter
open Vive.Core Reference Library Collection

namespace Cursor
variable (c : Cursor)
local notation "e" => c.input
local notation "s" => c.toScan
private theorem removal (a : (s).active) :
    Plan.remove.result e = Mutation.return_ (s).take.table (s).item := by
  change Mutation.Edit.vacate.perform (value e Ring.Plan.row) (index e Plan.src) (.word 0)=_
  rw [input,table,read_]
  have count : (s).count-1=(s).take.count := by
    change (s).written+(s).left-1=(s).written+(c.ring.len-(c.seen+1))
    unfold Scan.left Scan.active at *;omega
  simp only [Scan.table,Scan.result,Ring.Data.storage,Mutation.Edit.perform,c.sound.live a,Option.join,count];rfl

theorem taken : Plan.next.spec e=c.next := by
  have before : value e Plan.scan=(s).role := c.old _
  by_cases a : (s).active
  · have yes : Question.test e (.edit Plan.remove) := by change (Plan.remove.result e).ok=true; rw [c.removal a];rfl
    have source : value e Plan.remove.revised=(s).take.table := congrArg Mutation.Update.table (c.removal a)
    have item : value e Plan.remove.removed=(s).item := congrArg Mutation.Update.item (c.removal a)
    let i := Plan.after e Plan.src
    have pos : index e i=(s).take.src := c.advance _ _ _ (c.read_ _) a
    have out : value e (tuple [Plan.role Plan.remove.revised i Plan.dst (Plan.left-1)])=(s).take.visit := by
      change Value.record [value e (Plan.role Plan.remove.revised i Plan.dst (Plan.left-1))]=_
      rw [role,source,pos]
      unfold input; rw [head,write_,remaining c _ a];rfl
    have hit : Plan.next.answer e =
        ⟨true,[none,tuple [Plan.role Plan.remove.revised i Plan.dst (Plan.left-1)],Plan.remove.removed],[]⟩ := by
      simp only [Plan.next,Contract.answer,Adapter.Diagram.eval,zero,yes,a,not_true_eq_false,↓reduceIte,
        Plan.advanced,success];rfl
    rw [Contract.spec,hit]
    simp only [Plan.next,interpret,List.map_cons,Option.map,before,out,item,next,if_pos a];rfl
  · simp only [Plan.next,Contract.spec,Contract.answer,refuse,Adapter.Diagram.eval,zero,a,not_false_eq_true,
      ↓reduceIte,interpret,List.map_cons,Option.map,before,next];rfl
end Cursor

namespace Pending
variable (p : Pending)
local notation "e" => p.input
local notation "s" => p.toScan
private theorem inserted : Plan.insert.result e = Mutation.return_ ((s).put p.value).table := by
  change Mutation.Edit.occupy.perform (Collection.value e Ring.Plan.row) (index e Plan.dst) p.value=_
  rw [input,Cursor.table,Cursor.write_]
  have count : (s).count+1=((s).put p.value).count := by
    unfold Scan.count;rw [Scan.put_size];change (s).written+(s).left+1=(s).written+1+(s).left;omega
  simp only [Scan.table,Scan.result,Ring.Data.storage,Mutation.Edit.perform,p.sound.vacant p.vacant,count];rfl
theorem filled : Plan.put.spec e=p.put := by
  have yes : Question.test e (.edit Plan.insert) := by change (Plan.insert.result e).ok=true;rw [p.inserted];rfl
  have source : Collection.value e Plan.insert.revised=((s).put p.value).table := congrArg Mutation.Update.table p.inserted
  let j := Plan.after e Plan.dst
  have pos : index e j=((s).put p.value).dst := by
    unfold Scan.dst;rw [Scan.put_size]
    exact p.toCursor.advance _ _ _ (p.toCursor.write_ _) (Nat.lt_of_lt_of_le p.vacant p.sound.bound)
  have out : Collection.value e (Plan.role Plan.insert.revised Plan.src j Plan.left)=((s).put p.value).role := by
    rw [role,source,pos,input,Cursor.head,Cursor.read_,Cursor.left_];rfl
  have hit : Plan.put.answer e=⟨true,[none,none,Plan.role Plan.insert.revised Plan.src j Plan.left],[]⟩ := by
    simp only [Plan.put,Contract.answer,Adapter.Diagram.eval,yes,↓reduceIte,Plan.advanced,success];rfl
  rw [Contract.spec,hit]
  have held : Collection.value e Plan.visit=(s).visit := p.toCursor.held _
  simp only [Plan.put,interpret,List.map_cons,Option.map,out,held];rfl
end Pending

end ViveProofs.Libraries.Authored.DequeFilter
