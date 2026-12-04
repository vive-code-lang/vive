-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.SafetyAgreement.Faults
import ViveProofs.Typing.Producer.Protocol.Callback.Admission

/-! Calls that need disposal under the least active fault policy are excluded by the actual admission checker for the reused worker. The disposal obligations are therefore settled at those calls. -/
namespace ViveProofs.Typing.Producer.SafetyAgreement

open Vive.Core Vive.Core.Typing Admission KeyLower Packages

open Instances (Denied)
open Requirements (Inference)

private theorem restricts (sub : xs ⊆ ys) (h : Denied s policy xs i) : Denied s policy ys i := by
  induction h with
  | violation m bad => exact .violation (sub m) bad
  | caller m select _ ih => exact .caller (sub m) select ih

/-- A violating monomorphic path yields an unconditional exclusion
    under the actual call policy, including instance-specific decisions. -/
theorem Routes.excluded (routes_ : Routes g s supplied_) (read : s.callRestrictions supplied_ .noFault = .ok r)
    (m : q ∈ g.procs) (used : q.Invokes name []) (reason : Restricted g s name) :
    r.callEffect name [] = .excluded := by
  rcases routes_.supply with ⟨rfl,plain⟩ | includes
  · have blocked : name ∈ r.blocked := (Checked.restrictions_exact read).mpr (Denied.excluded reason)
    rw [Requirements.plain_effect plain read,if_pos (Std.HashSet.mem_iff_contains.mp blocked)]
  have path := restricts includes reason
  have yes : r.contains name [] := (Instances.contains_iff read (mono name)).mpr (by rwa [if_pos path.member])
  have answer := Instances.callEffect_selected routes_.unique read (by simp [Instances.Ground]) (routes_.selects q m name used) path.member
  exact answer.trans (if_pos yes)

theorem guards {unit : Admission.Prepared} (src : Vive.Core.check raw = .ok unit.checked)
    (stage : Admission.Safety unit s supplied_) (keep : sourceGraph? unit.checked all = .ok (some g))
    (targets : Preparation.Targets g) (cb : Requirements.Callbacks g)
    (r : Inference s supplied_ seeds table) (vis : Requirements.Visits g n) (chosen : Typing.Faults.collect g n = .ok n.faulty) :
    Guards g r.ctx n := by
  intro q m pc ins local_ _ seen hit name ts args w y z eq_ fault
  cases eq_
  cases (concrete_calls src keep targets m seen hit).2
  have reason := restricted src stage keep targets cb vis chosen name (Std.HashSet.mem_iff_contains.mpr fault)
  have barred := (routes src stage keep).excluded r.effects m (.inl ⟨local_,pc,_,_,_,_,seen,hit⟩) reason
  unfold Requirements.settles
  rw [show r.ctx.faults.callEffect name [] = .excluded from barred]

theorem fromFiles {unit : Admission.Prepared} (files_ : Vive.Compiler.fromFiles texts = .ok unit.checked)
    (stage : Admission.Safety unit s supplied_) (keep : sourceGraph? unit.checked all = .ok (some g))
    (targets : Preparation.Targets g) (r : Inference s supplied_ seeds table)
    (vis : Requirements.Visits g n) (chosen : Typing.Faults.collect g n = .ok n.faulty) :
    Guards g r.ctx n := by
  have parent := (Protocol.Callback.fromFiles files_).providers.calls
  have cb : Requirements.Callbacks g := fun q m=>parent q ((sourceGraph_workers keep).2.2 _ m).1
  obtain ⟨_,_,files_⟩ := Result.bind_ok files_
  obtain ⟨_,_,src⟩ := Result.bind_ok files_
  exact guards src stage keep targets cb r vis chosen

end ViveProofs.Typing.Producer.SafetyAgreement
