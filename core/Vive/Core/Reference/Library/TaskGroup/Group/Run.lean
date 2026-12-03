-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Start

/-! The public group under its raw provider contract. Every
    completed interpreter invocation has a trace of the
    selected calls and satisfies the full group postcondition. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Provider (Oracle Execution)
open Dialogue (Env Guarantees visible Trace)
variable {l : Linked source p q} {x : Input} {oracle : Oracle σ} {load : σ → Store}

def Input.env (x : Input) := Env.initial x.args x.memory x.policy

private theorem launched : enabled.holds x.env ↔ x.workers ≠ 0 := by
  have zero : (0 : UInt64).toNat = 0 := rfl
  change decide (0 < x.workers) = true ↔ _
  simp only [decide_eq_true_eq,UInt64.lt_iff_toNat_lt,ne_eq,←UInt64.toNat_inj,zero]
  omega

theorem Workflow.run {journal : Journal α} {allowed : Prop} {bindings : Bindings}
    (given : Workflow p oracle load bindings ty journal allowed x) (valid : allowed) (initial : live x (load h) clones flag) :
    Guarantees p oracle bindings.script x.env h (received journal x (load h) clones flag load) := by
  apply Guarantees.branch
  split
  · rename_i enabled_
    have ready := launched.mp enabled_
    have length_ : runOp x.env.policy (x.env.slots #[Dialogue.itemAt 0 1]) x.env.mem Dialogue.Primitive.length.code =
        .ok ⟨true,measured x,x.memory⟩ := x.length
    apply Guarantees.operate length_
    apply Guarantees.call
    intro stop m k ran
    obtain ⟨⟨slots,rfl,obs⟩,rfl,same⟩ := given.queried initial ran
    refine ⟨true,slots,rfl,queryProfile obs,?_⟩
    rw [←same] at initial ⊢
    exact given.checked ready valid rfl rfl obs rfl rfl initial
  · rename_i absent
    apply Guarantees.done
    exact .disabled (Classical.not_not.mp (mt launched.mpr absent))

theorem Supply.run (given : Supply l x oracle load) (valid : l.valid x.prepared) (initial : live x (load h) clones flag) :
    Guarantees p oracle l.bindings.script x.env h (post l.act x (load h) clones flag load) :=
  given.workflow.run valid initial

def Returned (p : Checked) (q : CheckedProc) (oracle : Oracle σ) (x : Input)
    (h : σ) (stop : Machine.Stop) (mem : Memory) (k : σ) :=
  ∃ out, Execution p x.policy oracle (Machine.frame q x.args) [] x.memory h out mem k ∧ visible 4 out = stop

variable (l : Linked source p q) (given : Supply l x oracle load)
  (valid : l.valid x.prepared) (initial : live x (load h) clones flag)
include given valid initial

theorem Linked.trace :
    Returned p q oracle x h stop mem k ↔
      ∃ log, Trace p oracle l.bindings.script x.env h log stop mem k := by
  have law := (given.run valid initial).supplied
  have claim := Dialogue.dialogue_sound l.cert.body (tag := stop) (m := mem) (k := k) law
  rw [Dialogue.Returned,l.cert.arity] at claim
  exact claim

theorem Linked.returns (run : Returned p q oracle x h stop mem k) :
    Outcome l.act x (load h) clones flag stop mem (load k) :=
  (given.run valid initial).holds ((l.trace given valid initial).mp run)

end Vive.Core.Reference.Library.TaskGroup.Group
