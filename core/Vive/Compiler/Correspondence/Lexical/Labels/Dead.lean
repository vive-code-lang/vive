-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Matching

/-! An explicit fault label contributes no finite ordinary answer. Its
    physical site is either unreachable along every validated incoming
    segment or proven unreachable from the initial frame. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Labels

def absent (proc : CheckedProc) (pc : Nat) :=
  ∀ p policy slots mem, ¬Reached p policy proc (.next ⟨proc,pc,slots⟩ [] mem)

abbrev CheckFault := (q : CheckedProc) → (pc : Nat) → Option (PLift (absent q pc))

def destination (absent? : CheckFault) (w : Worker) (at_ : Position) : Option Scalar → Destination
  | some _ => .of at_
  | none => if (absent? w.proc at_.pc).isSome then .of at_ else {}

private theorem impossible {w : Worker} {at_ : Position} {vars : Scope}
    (start : ((destination absent? w at_ none).accept vars).rep w p policy roots world x) : False := by
  obtain ⟨⟨site,slots,_,h,rfl⟩,visited⟩ := start
  cases e : absent? w.proc at_.pc with
  | none => simp [destination,e,Destination.accept,Endpoint.holds] at h
  | some proof =>
    simp only [destination,e,Option.isSome_some,↓reduceIte,Destination.of_accept,Endpoint.holds] at h
    obtain ⟨rfl,_⟩ := h
    exact proof.down _ _ _ _ visited

theorem dead {work : Script block} {w : Worker} {at_ : Position} : Implements w (destination absent? w at_ none).accept work post n := by
  intro σ p policy oracle calls meaning roots probe ok
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨x,a⟩ _ _ _ pre _; exact (impossible pre).elim
  · rintro ⟨x,a⟩ _ _ _ _ pre _ _; exact (impossible pre).elim
  · intro _ _ _ _ pre; exact (impossible pre).elim
  · intro _ _ _ _ pre; exact (impossible pre).elim

end Labels

end Vive.Compiler.Correspondence.Lexical
