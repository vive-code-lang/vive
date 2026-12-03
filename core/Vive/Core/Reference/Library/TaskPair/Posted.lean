-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Observe
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Physical
import Vive.Core.Reference.Interleaving.CallTree.Exact

/-! An atomic mark on the pair's journal identifies the
    corresponding raw ABI posting. A faithful provider
    updates the token registry and retains caller memory. -/
namespace Vive.Core.Reference.Library.TaskPair

open TaskGroup (Store)
open TaskGroup.Scheduled (Mark Notice Effects Update Publication)
open Cancellation (Emitted Registry Token Change)
open Interleaving.CallTree (projectedOracle Chain)
open Interleaving.Hosted (Driver)
open Dialogue (Reported Published)
variable {d : Driver σ} {load : σ → Registry}

private theorem recognized (n : Notice msg) (h : tokenMark n.marks = .atomic ev) : Emitted msg ev := by
  cases n with
  | atomic op emit => cases h; exact emit
  | read key ok slots =>
    change tokenMark (match slots[1]! with | some (.word w) => [.atomic (.load key w)] | _ => [.other]) = _ at h
    split at h <;> cases h
    rename_i seen
    exact .load seen
  | acquire key ok slots =>
    cases ok
    · cases h
    · change tokenMark [TaskGroup.Scheduled.takeMark key slots[2]!] = _ at h
      unfold TaskGroup.Scheduled.takeMark at h
      cases e : TaskGroup.Scheduled.readFull slots[2]! <;> rw [e] at h <;> cases h
  | unlock key value ok out => cases ok <;> cases h
  | retain | release => cases h

theorem issued (h : tokenMark (TaskGroup.Scheduled.reported msg) = .atomic ev) : Emitted msg ev := by
  unfold TaskGroup.Scheduled.reported at h
  cases note : TaskGroup.Scheduled.notice? msg <;> rw [note] at h
  · cases h
  · exact recognized _ h

structure Contract (p : Checked) (oracle : Provider.Oracle Registry) : Prop where
  publication : Provider.Supplies p oracle Published
  change : ∀ m h msg n k event, Reported oracle m h msg n k → Emitted msg event → Cancellation.Change h event k ∧ n = m

theorem Contract.abi (h : Contract p (projectedOracle d load)) : Publication p d := by
  intro name q leaf found native args m before out after sent
  obtain ⟨decl,tag,call_⟩ := sent
  exact h.publication name q leaf found native args m (load before) out (load after) ⟨decl,tag,before,after,rfl,rfl,call_⟩

def wrap (cells : Registry) : Store := ⟨fun _ => .closed,fun _ => 0,cells⟩

private theorem shape (xs : List Mark) : tokenMark xs = .other ∨ ∃ e, tokenMark xs = .atomic e := by
  unfold tokenMark
  split
  · exact .inr ⟨_,rfl⟩
  · exact .inl rfl

private theorem token (h : Contract p (projectedOracle d load))
    (sent : Interleaving.CallTree.Answered d load decl args m before out after) :
    Effects m (wrap before) (observe.answer decl args m out) out.mem (wrap after) := by
  simp only [observe,TaskGroup.Scheduled.observe]
  cases leaf : decl.nativeLeaf
  · exact .step .other .nil
  rename_i role
  cases role <;> try exact .step .other .nil
  rename_i name
  let msg := Dialogue.Exchange.mk (.external name) args out.ok out.slots
  change Effects m (wrap before) [tokenMark (TaskGroup.Scheduled.reported msg)] out.mem (wrap after)
  rcases shape (TaskGroup.Scheduled.reported msg) with none_ | ⟨event,eq⟩
  · rw [none_]; exact .step .other .nil
  have posted : Reported (projectedOracle d load) m before msg out.mem after := ⟨decl,leaf,sent⟩
  obtain ⟨step,mem⟩ := h.change _ _ _ _ _ _ posted (issued eq)
  rw [eq,mem]
  exact .step (.atomic step) .nil

theorem Contract.effects (h : Contract p (projectedOracle d load)) (chain : Chain d load policy m before log n after) :
    Effects m (wrap before) (observe.log log) n (wrap after) := by
  induction chain with
  | nil => exact .nil
  | operation act _ ih => exact (TaskGroup.Scheduled.effectOf act).append ih
  | answer sent _ ih => exact (token h sent).append ih

end Vive.Core.Reference.Library.TaskPair
