-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Compacting.State

/-! Interpret the compaction role and its remaining count. A
    successful visit or refill transfers the entire resident,
    including any nested owned values. -/
namespace Vive.Core.Reference.Library.Collection

namespace Compacting

namespace Task
variable (t : Task)
local notation "s" => (t.scan)
local notation "r" => (t.env)
@[simp] theorem cursor : value r Plan.cur=(s).value := rfl
@[simp] theorem role : value r Plan.token=(s).token := rfl
@[simp] theorem datum : value r Plan.item=t.item := rfl
@[simp] theorem seed_ : value r Plan.seed=t.seed := rfl
theorem tag (clone : Bool) (v : Scan) (h : value r term=v.token) :
    value r (Plan.tagged clone term)=v.tagged clone t.seed := by
  cases clone
  · exact h
  · simp [Plan.tagged,Scan.tagged,h]
@[simp] theorem marked (c : Bool) : value r (Plan.tagged c Plan.token)=t.token c := tag t c _ (role t)
@[simp] theorem left_ : index r Plan.left=(s).left := UInt64.toNat_ofNat_of_lt' (s).small
@[simp] theorem mem_ : (r).mem=(s).mem := rfl
@[simp] theorem policy_ : (r).policy=(s).policy := rfl
theorem field (v : Scan) (cur : value r c=v.value) (count : index r n=v.left) :
    value r (Plan.role c n)=v.token := by
  have eq : evaluate r n=v.left.toUInt64 := by rw [←count]; simp [index]
  simp [Plan.role,Scan.token,eq,cur]
theorem fewer (hit : (s).current=some x) : index r (Plan.left-1)=(s).drop.left := by
  rw [Laws.sub _ (by simp; exact (s).live hit),left_,Laws.atOne]
  have := (s).before hit; omega
theorem taken (hit : (s).current=some x) : Plan.first.result r=Mutation.return_ (s).drop.value x := by
  change Mutation.Edit.next.perform (s).value 0 _=_
  simp [Scan.value,Mutation.Edit.perform,(s).remove hit]; rfl
theorem next_ok (hit : (s).current=some x) : Question.test r (.edit Plan.first) := by
  change (Plan.first.result r).ok=true
  rw [taken t hit]; rfl
theorem old (hit : (s).current=some x) : value r Plan.old=x := by
  change (Plan.first.result r).item=x; rw [taken t hit]; rfl
theorem dropped (hit : (s).current=some x) : value r Plan.first.revised=(s).drop.value := by
  change (Plan.first.result r).table=_; rw [taken t hit]; rfl
theorem after (hit : (s).current=some x) : value r Plan.after=(s).drop.token := field t _ (dropped t hit) (fewer t hit)

private theorem written (v : Scan) (x : Value) (h : v.holes>0) :
    Mutation.Edit.refill.perform v.value 0 x=Mutation.return_ (v.put x).value := by
  simp [Scan.value,Mutation.Edit.perform,v.retained h]; rfl
theorem updated (h : (s).holes>0) : Plan.set.result r=Mutation.return_ ((s).put t.item).value :=
  written _ _ h
theorem update (h : (s).holes>0) : value r (Plan.role Plan.set.revised Plan.left)=((s).put t.item).token := by
  apply field
  · change (Plan.set.result r).table=_; rw [updated t h]; rfl
  · exact left_ t
theorem replenished (hit : (s).current=some x) (v : Term) :
    (Plan.later v).result r=Mutation.return_ ((s).drop.put (value r v)).value := by
  change Mutation.Edit.refill.perform (value r Plan.first.revised) 0 ((capture v).value r)=_
  rw [dropped t hit,captured]
  exact written _ _ (by unfold Scan.drop; simp)
theorem source (hit : (s).current=some x) (v : Term) :
    value r (Plan.later v).revised=((s).drop.put (value r v)).value := by
  change ((Plan.later v).result r).table=_
  rw [replenished t hit]; rfl
theorem next (hit : (s).current=some x) (v : Term) :
    value r (Plan.next v)=((s).drop.put (value r v)).token := field t _ (source t hit v) (fewer t hit)
theorem complete (v : Scan) (c : value r term=v.value) : value r (ready term)=v.vector ∧ work term r=v.size := by
  have end_ : value r (ready term)=(Mutation.Edit.closeCursor.perform ((capture term).value r) 0 (.word 0)).item := rfl
  rw [end_,captured,work,c]
  exact ⟨v.closing,v.cost⟩
end Task
end Compacting

end Vive.Core.Reference.Library.Collection
