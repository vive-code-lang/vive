-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Compacting.Fields

/-! The probe lends the first unread resident when the selected
    interval is nonempty, retaining its full input role. -/
namespace Vive.Core.Reference.Library.Collection

namespace Compacting

namespace Plan
def one := part scan 0 1
def sample := edit .sliceItem one
def probe := readOnly [token.ref] 1 <| .branch (.cmp .eq left 0) no
  (.branch (.range scan 0 1) (.branch (.edit sample) (yes [sample.removed.ref]) no) no)
end Plan

namespace Task
variable (t : Task)
def loan := (t.scan.token).reference
def probe := t.call #[some t.loan,none] (t.scan.current.map fun x => #[some t.loan,some x.reference])
private theorem rest (hit : t.scan.current=some x) : ∃ xs,t.scan.remaining=x::xs := by
  cases e : t.scan.unread <;> simp [Scan.current,e] at hit
  subst x; simp [Scan.remaining,e]
private theorem data : Plan.scan.view t.env=t.scan.remaining.toArray.toSubarray := by
  change t.scan.cursor.pending.toArray.toSubarray = _
  rw [Core.Compaction.pending_toArray,Scan.cursor,Core.Compaction.unread_mk]
private theorem range (hit : t.scan.current=some x) : Question.test t.env (.range Plan.scan 0 1) := by
  rw [Laws.range,data]
  obtain ⟨xs,e⟩ := rest t hit
  simp [Array.toSubarray,Subarray.size,e]
private theorem first (x : Value) (xs : List Value) : ((x::xs).toArray.toSubarray 0 1)[0]?=some x := by
  let view := (x::xs).toArray.toSubarray 0 1
  have h : 0<view.size := by simp [view,Array.toSubarray,Subarray.size]
  change view[0]?=some x
  rw [getElem?_pos view 0 h]
  have e : view.start+0<view.array.size := by simp [view,Array.toSubarray]
  change some view.array[view.start+0]=some x
  simp [view,Array.toSubarray]
private theorem read (hit : t.scan.current=some x) :
    (Plan.sample.result t.env).ok ∧ value t.env Plan.sample.removed=x := by
  have one : (capture Plan.one).value t.env=Value.slice t.scan.remaining.toArray 0 1 := by
    rw [captured,Plan.one,Laws.partValue,Laws.descriptor,data]
    simp [Array.toSubarray]
  have pred : Plan.sample.result t.env=Mutation.return_ ((capture Plan.one).value t.env) x := by
    change Mutation.Edit.sliceItem.perform ((capture Plan.one).value t.env) 0 _=_
    obtain ⟨xs,e⟩ := rest t hit
    rw [one,e,Mutation.Edit.perform,first]
  change (Plan.sample.result t.env).ok ∧ (Plan.sample.result t.env).item=x
  rw [pred]; exact ⟨rfl,rfl⟩
theorem exact_probe : Plan.probe.spec t.env=t.probe := by
  unfold Plan.probe; rw [Laws.read]
  have from_ : value t.env Plan.token.ref=t.loan := rfl
  cases hit : t.scan.current
  · simp [Adapter.Diagram.eval,t.scan.empty hit,no,probe,hit,call,Laws.observed,interpret,fill,from_]
  · rename_i x
    have ok : Question.test t.env (.edit Plan.sample) := (read t hit).1
    have ref_ : value t.env Plan.sample.removed.ref=x.reference := congrArg Value.reference (read t hit).2
    simp [Adapter.Diagram.eval,Nat.ne_of_gt (t.scan.live hit),range t hit,ok,yes,ref_,probe,hit,call,Laws.observed,interpret,fill,from_]
end Task
def Reader.probe? := Delegate.lift (c:=Plan.probe) Task.probe Task.env Task.exact_probe
end Compacting

end Vive.Core.Reference.Library.Collection
