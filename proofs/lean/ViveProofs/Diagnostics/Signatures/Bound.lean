-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Expansion
import ViveProofs.Diagnostics.Signatures.Providers
import ViveProofs.Diagnostics.Signatures.Slices
import ViveProofs.Diagnostics.Signatures.Floats
import ViveProofs.Diagnostics.Signatures.Scope
import Vive.Core.Check.Origin

/-! Every local fault surviving declaration binding is derived from one input declaration. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open Admission
open SourceRows (loop)

private theorem reverse (h : Links srcs ds) : Links srcs ds.reverse := fun d m => h d (List.mem_reverse.mp m)

theorem bound (ok : bindBodies p concrete deps memo = .ok out) : Links p.procs out.locals := by
  unfold bindBodies at ok
  obtain ⟨expanded_,read,ok⟩ := Result.bind_ok ok
  obtain ⟨parallel_,forward_,ok⟩ := Result.bind_ok ok
  obtain ⟨⟨lowered,workers,authored,residents⟩,lower,ok⟩ := Result.bind_ok ok
  obtain ⟨scope,link,ok⟩ := Result.bind_ok ok
  have before := (((expanded read).trans (providers forward_)).trans (slices lower)).trans (renamed link)
  obtain ⟨full,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨locals,scan,ok⟩ := Result.bind_ok ok
  have reported := loop (Links p.procs) scan Links.empty (by
    intro d mem prior kept
    have src := before d mem
    unfold Result.Ensures
    intro value step
    split at step
    · obtain ⟨instances,made,step⟩ := Result.bind_ok step
      obtain ⟨next,run,step⟩ := Result.bind_ok step
      cases Except.ok.inj step
      apply loop (Links p.procs) run kept
      intro x member v earlier
      simp only [pure_bind,Result.ensures_pure]
      exact Links.cons.mpr ⟨src.after (float made member),earlier⟩
    · repeat' first
        | (cases Except.ok.inj step
           exact Links.cons.mpr ⟨src.after (.same ⟨rfl,rfl,rfl⟩ rfl),kept⟩)
        | obtain ⟨_,_,step⟩ := Result.bind_ok step
        | split at step)
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  cases authored <;> try simp only [pure_bind] at ok
  case' some => obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  all_goals
    cases Except.ok.inj ok
    exact reverse reported

theorem sources {o : Admission.Origin} (accepted : o.Produces p concrete excluded graph) :
    Links p.procs o.source.procs := by
  obtain ⟨b,run,src,_⟩ := accepted.bound
  have eq := (bound_records run).2.1
  rw [←src,eq]
  simpa using bound run

end ViveProofs.Diagnostics.Signatures
