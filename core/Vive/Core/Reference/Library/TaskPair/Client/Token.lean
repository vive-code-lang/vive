-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Client.Select

/-! Creation either selects a fresh token with clear bits
    or refuses. The final release of that token restores
    the registry even when a task signalled it. -/
namespace Vive.Core.Reference.Library.TaskPair.Client

open Interleaving.CallTree (Selection cut serial projectedOracle)
open Interleaving.Hosted (Driver)
open Cancellation (Registry packed)
open TaskGroup (Atomic)open Cancellation (put Change Response)
open Cooperative (states)
variable {d : Driver σ} {load : σ → Registry} {p : Checked}
  (given : TaskPair.Contract p (projectedOracle d load))
include given

private theorem token {op : Cancellation.Operation} (f : Atomic p dst op) (body : Selection p f.name serial)
    (called : cut d load p policy (.external f.name) (op.arguments key) m h out k) :
    ∃ e, Response key op e (Dialogue.visible (op.arguments 0).size (.returned out.ok out.slots)) ∧
      Change h e k ∧ out.mem = m := by
  have actual := (Interleaving.CallTree.cut_at f.found f.ordinary).mp called
  have local_ := body.serialized f.found f.ordinary actual
  have faithful : Cancellation.Faithful (projectedOracle d load) id := fun _ _ _ _ _ _ ran decl =>
    (given.change _ _ _ _ _ _ ran decl).1
  obtain ⟨_,event,seen,ran,step,result_⟩ := Cancellation.Operation.effect f.cert given.publication faithful local_
  rw [f.size] at result_
  exact ⟨event,result_,step,(given.change _ _ _ _ _ _ seen ran).2⟩

theorem Methods.createReply (f : Methods p) (call_ : cut d load p policy (.external f.create.name) #[none] m h out k) :
    out.mem = m ∧ ((out.ok = false ∧ Prefix #[none] out.slots ∧ k = h) ∨
      ∃ key, out.ok = true ∧ Prefix #[packed key] out.slots ∧ h key = none ∧ k = states h key 0 0) := by
  obtain ⟨e,res,update,mem⟩ := token given f.create f.opens (key := 0) call_
  refine ⟨mem,?_⟩
  generalize eq : Dialogue.visible _ _ = raw at res
  cases res with
  | created =>
    cases update with | created old =>
    obtain ⟨yes,see⟩ := TaskGroup.Scheduled.visible_prefix (expected := #[packed _]) eq
    exact .inr ⟨_,yes,see,old,rfl⟩
  | refused =>
    cases update
    obtain ⟨no,see⟩ := TaskGroup.Scheduled.visible_prefix (expected := #[none]) eq
    exact .inl ⟨no,see,rfl⟩

theorem Methods.releaseReply (f : Methods p) (vacant : before key = none)
    (call_ : cut d load p policy (.external f.release.name) #[packed key] m (states before key 0 flag) out k) :
    out.mem = m ∧ out.ok = true ∧ Prefix #[none] out.slots ∧ k = before := by
  obtain ⟨e,res,update,mem⟩ := token given f.release f.ends (key := key) call_
  generalize eq : Dialogue.visible _ _ = raw at res
  cases res
  obtain ⟨yes,see⟩ := TaskGroup.Scheduled.visible_prefix (expected := #[none]) eq
  refine ⟨mem,yes,see,?_⟩
  cases update with | released live =>
  simp only [Cooperative.states_at,Option.some.injEq] at live
  rw [←live]
  funext i
  by_cases hit : i = key <;> simp [states,put,Cancellation.release,vacant,hit]

end Vive.Core.Reference.Library.TaskPair.Client
