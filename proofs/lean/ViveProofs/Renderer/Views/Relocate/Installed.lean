-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Relocate.Address
import ViveProofs.Renderer.Views.Relocate.Replay

/-! Interpret the three supplied runtime helpers at an active
    preheader. The returned array heap mirrors the actual flat copy
    at each live byte before the final ordinary lane resumes. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

open Renderer.Copying.Allocations (Mirror)
open C.Views.Program (Passage)
variable {w : C.Views.Worker} {p : Plan} {c : Check w p} {s : C.Views.Slots} {j : Job} {m : Heap}

structure Runtime (header : String) (clang : Bool) where
  trip : C.Scalar.Ordered.Trips.Checked header
  span : C.Scalar.Ordered.Span.Checked header
  copy : C.Copying.Ordered.Checked clang header

def Runtime.read? (header : String) (clang : Bool) : Option (Runtime header clang) := do
  let t ← C.Scalar.Ordered.Trips.inspect? header
  let u ← C.Scalar.Ordered.Span.inspect? header
  if ok : C.Copying.Ordered.Checked clang header then return ⟨t,u,ok⟩
  none

def Performs (rt : Runtime header clang) (helper : C.Scalar.Helpers) (w : C.Views.Worker) (p : Plan)
    (j : Job) (s : C.Views.Slots) (m : Heap) (bases : Bases) (flat : C.Copying.Bytes UInt8) :=
  j.require rt.trip rt.span p.minimum = some (j.test p.minimum) ∧
  (j.test p.minimum → ∃ sample moved slots target,
    j.history m j.skip = some sample ∧
    C.Copying.Ordered.invoke header clang helper (supplied j bases) flat = some moved ∧ Mirror bases sample.heap moved ∧
    p.publish j w.vars s = some slots ∧ C.Views.run w p.front ⟨p.body,slots,sample.heap⟩ = .running target ∧
    p.finish j w s m = some target)

theorem performs (rt : Runtime header clang) (a : Inputs c j s) (initial : Mirror bases m flat)
    (ready : j.test p.minimum → ∃ base, Covered j.view base m) : Performs rt h w p j s m bases flat := by
  refine ⟨helpers rt.trip rt.span,?_⟩
  intro taken
  obtain ⟨base,live⟩ := ready taken
  obtain ⟨_,room,pos⟩ := takes.mp taken
  have upper : j.skip ≤ j.laps.toNat := by unfold Job.skip; omega
  obtain ⟨data,updated,history,invoked,map⟩ := linked (helpers:=h) rt.copy room live initial
    (show 0 < j.skip by unfold Job.skip; omega) upper
  obtain ⟨target,post,_⟩ := replay (find:=fun _ => none) (ks:=[]) a taken live
  rw [←supplied_eq room pos] at invoked
  refine ⟨data,updated,_,target,history,invoked,map,a.publish,?_,post⟩
  simp only [Plan.finish,history,a.publish,bind,Option.bind] at post
  split at post
  · rename_i eq
    cases Option.some.inj post
    exact eq
  · contradiction

end ViveProofs.Renderer.Views.Relocate
