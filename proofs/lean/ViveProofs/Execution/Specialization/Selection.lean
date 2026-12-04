-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Preparation
import ViveProofs.Execution.Specialization.Refusals
import Vive.Core.Reference.Typing.Code

/-! A concrete image reissues ordinary instructions after declaration and operand elaboration. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open Reference

theorem reissued {o : Admission.Origin} (ok : o.Produces src mode except_ p) (source : Batch o.source.procs)
    (aliases : ∀ d ∈ o.source.procs, Aliases d) : Typed.NoKeys p := by
  intro q mem
  by_cases impl : Typing.body q
  · exact allocated ok mem (fun s frame => ready ok mem frame impl (resolver source (aliases _ s.member)))
  intro i ins hit
  exact (impl (localProc ok mem hit)).elim

open KeyLower
open ViveProofs.Typing.Producer.Images (stages)

theorem rechecked {image : ConcreteImage} (done : image.recheck = .ok g) (clean : Seeds image.program) : Typed.NoKeys g := by
  obtain ⟨o,ok⟩ := image.recheck_bodies done
  obtain ⟨raw,read,same,_⟩ := ok.bound
  have batch := bound read clean
  have names_ := Working.bound read (fun _ d mem => (clean d mem).2.2)
  rw [same] at batch names_
  exact reissued ok batch names_

private theorem pruned (cut : Pruned p g) (h : Typed.NoKeys p) : Typed.NoKeys g := by
  intro q mem
  obtain ⟨prev,old,frame⟩ := cut.worker mem
  have eq := congrArg Keyless frame.unhide
  change Keyless q = Keyless prev at eq
  exact eq.symm ▸ h _ old

/-- Every body reached through the public reference runner has resolved
    key operations after lowering its selected root. -/
theorem lowered (library : Library) (source : Source p) (ran : lowerKeys p name = .ok graph) : Typed.NoKeys graph := by
  obtain ⟨_,_,_,_,made,run,cut⟩ := lowerKeys_build ran
  exact pruned cut (rechecked run (built source (.inr library) made))

/-- Specializing any batch, including a batch whose lexical bodies are
    entirely reusable, leaves concrete calls for structural key operations. -/
theorem specialized (library : Library) (source : Source p) (ran : p.specializeRoots roots = .ok (g,names_)) :
    Typed.NoKeys g := by
  rcases stages ran with empty|⟨_,reuse_⟩|⟨_,_,_,_,_,made,again,cut⟩
  · simp [Typed.NoKeys,empty]
  · exact fun q m => reusable_keys ((sourceGraph_workers reuse_).2.2 q m).2
  exact pruned cut (rechecked again (built source (.inr library) made))

/-- The file compiler supplies all lexical premises, including binding
    names, for any successful configuration and selected root. -/
theorem file_keys (library : Library) (source : Vive.Compiler.fromFiles files cfg = .ok p)
    (ran : p.prepareRoots root = .ok (g,names_)) : Typed.NoKeys g := by
  obtain ⟨_,_,source⟩ := bind_ok source
  obtain ⟨_,_,source⟩ := bind_ok source
  obtain ⟨_,_,accepted⟩ := bind_ok source
  rw [Surface.RootSelection.cached_eq] at ran
  exact specialized library (.of_check accepted) ((Surface.RootSelection.singleton_iff p root).mpr ran)

end ViveProofs.Execution.Specialization
