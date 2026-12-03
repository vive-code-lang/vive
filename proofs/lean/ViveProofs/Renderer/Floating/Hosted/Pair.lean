-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Hosted.Dispatch
import ViveProofs.Renderer.Hosted.Dispatch

/-!
# Coupling a handled C call and a source worker transition

The relation tracks a typed ordinary activation and its suspended
callers, or an observed result of the root. At a native event each
possible host reply is paired in both directions. The unchanged
caller stack, retained live operands, and word or float results
satisfy the same invariant at the selected continuation.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference Machine
open Native.FloatingC.Hosted (Site Image)
open Native.FloatingC.Group (Member)
open Native.FloatingC.Flow (Request request_spec)
open Vive.IEEE.Ambient.Formula (Host)
open Vive.C.Scalar (Store)
open Vive.C.Floating.Program (State)
open Group (Here Situated Active Stack)
open ViveProofs.Renderer.Hosted (Matched)

variable {p : Checked} {u : Vive.C.TranslationUnit} {img : Image p name sym u}
variable {f : Member p u} {r : Request} {site : Site f r} {pc n : Nat} {s : Slots} {store : Store}

inductive Related (img : Image p name sym u) (mem : Memory) (cost : Nat) : Next → State → Prop where
  | done {pc : Nat} {store : Store} (ret : img.proc.code[pc]? = some (.ret ok)) (here : Here img.root pc slots store) :
      Related img mem cost (.stop (.returned ok slots) mem) (.returned ok store)
  | more (here : Situated img left src parents target) (spent : img.Forward → left < cost) :
      Related img mem cost (.next src parents mem) target

abbrev Agreement (img : Image p name sym u) (policy : RunPolicy) (platform : Vive.C.Floating.Platform)
    (host : Host σ) (frame : Machine.Frame) (stack : List Continuation) (mem : Memory) (cost : Nat)
    (target : State) (st : σ) :=
  Matched (Source p policy host frame stack mem st) (Target u platform host target st) (Related img mem cost)

theorem paired_reply (valid : site.Valid) (fetch : f.request pc = some r)
    (active : Active img f old pc s store) (held : Stack img f old stack parents n)
    (got : Response site host s mem start out stop) :
    Related img mem (Group.budget img f pc+n) (.next (sourceReturn f r s out) stack out.mem)
      (Group.state f (Native.FloatingC.Hosted.resume r out.ok) (delivered site store out) parents) := by
  obtain ⟨xs,given⟩ := (enter valid fetch active.here).ready
  have answer := Ambient.Leaves.response site.leaf given got
  have persists := retain valid fetch given answer active.retained
  have here := leave valid fetch active.here given answer
  rw [Ambient.Leaves.returned_memory answer]
  refine Related.more (.live ⟨active.member,here,persists⟩ held) ?_
  intro forward
  apply Nat.add_lt_add_right
  apply Group.drops forward active.member active.here (request_spec fetch).1
  have both : (Op.call r.name [] r.args []).canTakeFailure = true := rfl
  cases out.ok <;> simp [Instr.successors,Instr.edges,both,Native.FloatingC.Hosted.resume]

theorem handler (valid : site.Valid) (fetch : f.request pc = some r)
    (active : Active img f old pc s store) (held : Stack img f old stack parents n) :
    Agreement img policy platform host (Group.Frame f pc s) stack mem (Group.budget img f pc+n)
      (Group.state f pc store parents) st := by
  constructor
  · intro next final step
    obtain ⟨out,reply,rfl⟩ := (source_step site fetch).mp step
    exact ⟨_,(target_step valid fetch active.here mem).mpr ⟨out,reply,rfl⟩,paired_reply valid fetch active held reply⟩
  · intro next final step
    obtain ⟨out,reply,rfl⟩ := (target_step valid fetch active.here mem).mp step
    exact ⟨_,(source_step site fetch).mpr ⟨out,reply,rfl⟩,paired_reply valid fetch active held reply⟩

end ViveProofs.Renderer.Floating.Hosted
