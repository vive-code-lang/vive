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

theorem Retained.of_staging (valid : ValueInputs.validStaging d) : Retained d := by
  intro i range
  have bound := List.mem_range.mp range
  let s := d.args[i]
  have at_ : d.args[i]? = some s := getElem?_pos d.args i bound
  have member : s ∈ d.args := List.getElem_mem _
  simp only [ValueInputs.bodyScope,ValueInputs.formalName,Id.run,pure]
  split <;> try rfl
  unfold ValueInputs.retained
  by_cases take : s.name ∈ d.valueInputs
  · simp [at_,take]
  by_cases result : s.name ∈ d.stagedResults
  · have empty : d.stagedResults ≠ [] := fun h => by simp [h] at result
    simp only [ValueInputs.validStaging,Bool.or_eq_true,List.isEmpty_iff,empty,false_or,List.all_eq_true] at valid
    have slot := valid s member
    simp [take,result] at slot
    rcases slot with ⟨role,empty | key⟩
    · simpa [at_,empty,result] using role
    · simpa [at_,take,result,key] using role
  simp [at_,take,result]

theorem Retained.noStaging (h : d.stagedResults = []) : Retained d :=
  Retained.of_staging (by simp [ValueInputs.validStaging,h])

theorem Retained.produced {o : Admission.Origin} (ok : o.Produces input mode excluded p)
    (member : q ∈ p.procs) : Retained q.decl := Retained.of_staging (ok.scopeNames member).staging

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
