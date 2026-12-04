-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Managed.Values

namespace Vive.Core.Native.ObjectC.Managed
open Reference
open C.Objects.Managed (Action Permit Tree Output follow explore)
namespace Source

def finish : Machine.Next → Option Final
  | .stop (.returned flag s) m => some (flag,s,m)
  | _ => none

def step (p : Checked) : Machine.Next → Action Machine.Next
  | .next frame_ stack m => action p frame_ stack m
  | .stop .. => .next none

private theorem stopped (out : Machine.Stop) (m : Memory) (fuel : Nat) :
    follow (step p) finish permit_ fuel (some (.stop out m)) = finish (.stop out m) := by
  cases fuel <;> cases out <;> simp [follow,finish,step,Action.run]

theorem follows {q : Machine.Frame}
    (hit : follow (step p) finish (permit policy) fuel (some (.next q stack m)) = some (ok,slots,final)) :
    Machine.exec p policy fuel q stack m = .ok (.returned ok slots,final) := by
  induction fuel generalizing q stack m with
  | zero => contradiction
  | succ n ih =>
    rw [follow] at hit
    change follow (step p) finish (permit policy) n ((action p q stack m).run (permit policy)) = _ at hit
    cases go : (action p q stack m).run (permit policy) with
    | none => simp [go,follow] at hit
    | some next =>
      rw [go] at hit
      rw [Machine.exec,actual go]
      cases next with
      | next f ks mem => exact ih hit
      | stop x mem =>
        rw [stopped] at hit
        cases x <;> cases hit; rfl

def args (inputs : List UInt64) : Slots := (inputs.map fun n => some (.word n)).toArray.push none

def original (p : Checked) (q : CheckedProc) (inputs : List UInt64) (m : Memory) (fuel : Nat) :=
  explore (step p) finish fuel (some (.next (Machine.frame q (args inputs)) [] m))

def program (p : Checked) (q : CheckedProc) (xs : List UInt64) (m : Memory) (fuel : Nat) : Tree Output :=
  (original p q xs m fuel).observe (fun raw => (report fuel xs.length raw).map Subtype.val)

/-- Each represented return in the decision tree belongs to the
    actual serial interpreter under the specified allocator policy. -/
theorem execution (hit : (program p q xs m fuel).pick (permit policy) = some out) :
    ∃ slots final, Machine.exec p policy fuel (Machine.frame q (args xs)) [] m =
      .ok (.returned out.value.isSome slots,final) ∧ slots[xs.length]? = some (out.value.map value) ∧
      final.attempts = out.attempts ∧ final.held = out.held := by
  rw [program,Tree.pick_observe,original,C.Objects.Managed.follows] at hit
  obtain ⟨⟨flag,s,t⟩,run_,value_⟩ := Option.bind_eq_some.mp hit
  obtain ⟨e,_,rfl⟩ := Option.map_eq_some'.mp value_
  have ⟨ok,rest⟩ := e.property
  exact ⟨s,t,ok ▸ follows run_,rest⟩

end Source

end Vive.Core.Native.ObjectC.Managed
