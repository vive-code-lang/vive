-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Paths.Certificate
import ViveProofs.Scheduling.Copies.Run
import ViveProofs.Scheduling.Admission.Groups.Results

namespace ViveProofs.Scheduling.Admission.Paths
open Vive.Core Reference

open Interleaving
open Vive.Compiler.Correspondence.Lexical (resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned inputTypes)

namespace Certificate
variable (c : Certificate src compiled root target nominal) {d : Hosted.Driver σ}

@[simp] theorem width : resultWidth c.worker = resultWidth c.groups.worker := by
  simp only [resultWidth,worker,c.projection.header]

@[simp] theorem fits : aligned c.worker xs ↔ aligned c.groups.worker xs := by
  simp only [aligned,inputTypes,worker,c.projection.header]

private theorem initial :
    Runnable.boot c.worker (Lexical.arguments c.worker xs) m = c.projection.pair (c.groups.start xs m) := by
  rw [Lexical.arguments,c.width,c.projection.boot]
  rfl

private theorem located : Copies.Located c.groups.original.graph (c.groups.start xs m).1 :=
  Copies.Located.entry c.groups.original.lexical.selected

theorem delivered (distinct : ticks.Nodup)
    (copied : ResultAt c.groups.original.graph c.groups.worker policy (c.projection.provider d) cfg h votes xs m v final ticks) :
    ∃ vote, ResultAt c.graph c.worker policy d cfg h vote xs m v final ticks := by
  obtain ⟨slots,hs,bs,w,run,mem,values,views⟩ := copied
  obtain ⟨bits,step⟩ := c.projection.originalRun c.located distinct run
  refine ⟨fun i _ => bits i,slots,hs,bs,w,?_,mem,by rwa [c.width],views⟩
  rw [c.initial]
  exact step

/-- Use the policy of the original activation in each copy.
    Progress supplies a complete matching run on the same turns. -/
theorem replayed (fits : aligned c.worker xs)
    (reported : ResultAt c.graph c.worker policy d cfg h vote xs m v final ticks) :
    ResultAt c.groups.original.graph c.groups.worker policy (c.projection.provider d) cfg h (c.projection.choices vote) xs m v final ticks := by
  obtain ⟨slots,hs,bs,w,run,mem,values,views⟩ := reported
  obtain ⟨u,z,copy_⟩ := c.groups.ready (driver := c.projection.provider d) (cfg := cfg) (policy := policy) (mem := m)
    (host := h) (ticks := ticks) (vote := c.projection.choices vote) (c.fits.mp fits)
  have erased := c.projection.erase c.located copy_
  rw [c.initial] at run
  obtain ⟨returned_,same⟩ := Prod.mk.inj (Except.ok.inj (erased.symm.trans run))
  have result : u = .returned (.returned v.isSome slots) hs bs := by cases u <;> cases returned_; rfl
  rw [result,same] at copy_
  exact ⟨slots,hs,bs,w,copy_,mem,by rwa [c.width] at values,views⟩

end Certificate

end ViveProofs.Scheduling.Admission.Paths
