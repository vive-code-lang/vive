-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Cleanup
import ViveProofs.Typing.Producer.Entry

/-! The release set of a bank cleanup is computed in the body
    namespace. Private names of by-value inputs must describe
    the same retained slots as the public signature. -/
namespace ViveProofs.Typing.Producer

open Vive.Core Vive.Core.Typing

def Retained (d : Proc) := ∀ i ∈ List.range d.args.length, ValueInputs.retained (ValueInputs.bodyScope d) i = ValueInputs.retained d i

instance : Decidable (Retained d) := by unfold Retained; infer_instance

theorem Retained.noStaging (h : d.stagedResults = []) : Retained d := by
  intro i _
  simp only [ValueInputs.bodyScope,ValueInputs.formalName,h,Id.run,pure]
  split <;> try rfl
  unfold ValueInputs.retained
  cases read : d.args[i]? with
  | none => simp [read]
  | some s =>
    by_cases take : s.name ∈ d.valueInputs <;> simp [read,take]

theorem Issued.retained (made : Issued q c t) (same : Retained q.decl) (i : Nat) :
    ValueInputs.retained c.scope.decl i = ValueInputs.retained q.decl i := by
  by_cases here : i < q.decl.args.length
  · have original := congrArg (fun d => ValueInputs.retained d i) made.visible
    exact original.symm.trans (same i (List.mem_range.mpr here))
  simp [ValueInputs.retained,getElem?_neg q.decl.args i here,getElem?_neg c.scope.decl.args i (made.args ▸ here)]

theorem Issued.releases (made : Issued q c t) (same : Retained q.decl) :
    Check.Flow.Cleanup.Aligned c.scope.decl (env p q.decl plan) := by
  intro slot i hit
  have here : c.scope.slot i = slot := by simp [scope_slot made.recorded.trace.configured,getElem!_def,hit]
  simp only [cleanSlot,made.retained same,made.ty,here]
  rfl

theorem Issued.length (made : Issued q c t) : (env p q.decl plan).slots.size = c.scope.decl.slots.length := by
  simpa [env,Admission.layout] using congrArg List.length made.layout

theorem Issued.clear (made : Issued q c t) (same : Retained q.decl) (pt : Point) (row : Check.Flow.Payload)
    (width : row.live.size = (env p q.decl plan).slots.size)
    (ran : Check.transfer c.scope pc held (Check.Flow.promote c (.step (.bank .cleanup) y n) row).live (.bank .cleanup) = .ok (a,b)) :
    a = (advance (env p q.decl plan) {pt with frame := row.live} (.bank .cleanup) true).frame ∧
    b = (advance (env p q.decl plan) {pt with frame := row.live} (.bank .cleanup) false).frame := by
  simp [Check.Flow.promote,Check.Flow.retireWindows,Id.run,pure] at ran
  have size : row.live.size = c.scope.decl.slots.length := width.trans (made.length (p:=p) (plan:=plan))
  have hit := Check.Flow.Cleanup.success (made.releases (p:=p) (plan:=plan) same) size ran
  exact hit.1

end ViveProofs.Typing.Producer
