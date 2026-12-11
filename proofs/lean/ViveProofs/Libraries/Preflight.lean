-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface
import ViveProofs.Libraries.Entry
import Vive.Core.Reference.Library.Adapter.Proof

namespace ViveProofs.Libraries
open Vive.Core Reference Reference.Machine
open Library.Adapter (Preflight guardOp)
open Surface

/-- Actions before a refused preflight. No call, allocation, element
    access, write or provider operation is visible. -/
def checksInput : Surface.Action → Bool
  | .op op => guardOp op
  | .ret _ => true
  | .fault => false

private def Guarded (policy : RunPolicy) : Next → Prop
  | .next f ks m => ks = [] ∧ Preflight policy f m
  | .stop .. => True

private theorem guarded (ok : Preflight policy f m)
    (step : Provider.Step p policy oracle f [] m host next final) :
    (∀ a, action f.proc.code[f.pc]? = some a → checksInput a = true) ∧ Guarded policy next := by
  cases ok with
  | @ret pc q slots _ b h =>
    have ran : advance p policy ⟨q,pc,slots⟩ [] m = .ok (.stop (.returned b slots) m) := by
      simp [advance,h,pure,Except.pure]
    obtain ⟨rfl,_⟩ := Specification.step_of_advance ran step
    simp [h,action,checksInput,Guarded]
  | @jump pc q dst slots _ h next =>
    have ran : advance p policy ⟨q,pc,slots⟩ [] m = .ok (.next ⟨q,dst,slots⟩ [] m) := by
      simp [advance,h,pure,Except.pure]
    obtain ⟨rfl,_⟩ := Specification.step_of_advance ran step
    simp [h,action,Guarded,next]
  | @step pc op slots _ tag output mem q yes no site allowed effect rest =>
    have ran : advance p policy ⟨q,pc,slots⟩ [] m =
        .ok (.next ⟨q,if tag then yes else no,output⟩ [] mem) := by
      cases op <;> first | contradiction | simp [advance,site,effect,bind,Except.bind,pure,Except.pure]
    obtain ⟨rfl,_⟩ := Specification.step_of_advance ran step
    simp [site,action,checksInput,allowed,Guarded,rest]

private theorem guards (path : Path p policy oracle node host trace last final) (ok : Guarded policy node) :
    ∀ e ∈ trace, checksInput e.action = true := by
  induction path with
  | nil => simp
  | step first _ ih =>
    obtain ⟨rfl,ok⟩ := ok
    obtain ⟨safe,next⟩ := guarded ok first
    unfold record
    split
    · rename_i a h
      exact List.forall_mem_cons.mpr ⟨safe a h,ih next⟩
    · exact ih next

/-- Guard-only preflight transfers backwards through source correspondence:
    every trace of the expanded source has only guard and return actions. -/
theorem Entry.preflight (e : Entry s root) (safe : Preflight policy (frame e.proc args) m)
    (prefix_ : Traces e.meaning root policy oracle args m start trace last final) :
    ∀ step ∈ trace, checksInput step.action = true := by
  obtain ⟨proc,_,h,path,_⟩ := (trace_iff e.translation.selected.whole).mp prefix_
  cases Option.some.inj (h.symm.trans e.found)
  exact guards path ⟨rfl,safe⟩

end ViveProofs.Libraries
