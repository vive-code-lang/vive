-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Hosted.File
import Vive.Compiler.Optimization

/-!
# Numeric results as optimizer observations

The public observation used by the optimizer is the return status
and the ordered values of all formal parameters. The typed numeric
worker theorem observes the same positions, with vacant slots made
explicit. The environment and heap are compared separately.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference
open Vive.Compiler.Optimization (Outcome)

theorem visible_list (d : Proc) (s : Slots) :
    (visible d s).toList = (List.range d.args.length).map (s[·]!) := by
  apply List.ext_getElem
  · simp [visible]
  · intro i _ _
    simp [visible]

theorem visible_at (hi : i < d.args.length) : (visible d s)[i]! = s[i]! := by
  rw [getElem!_pos (visible d s) i (by simpa [visible] using hi)]
  simp [visible]

theorem observation_iff (env : Environment p σ) :
    SourceRun p name policy env args m st ok values final ↔
      Outcome p name policy env.serve args m st (some (ok,values.toList)) m final := by
  constructor
  · rintro ⟨q,slots,hit,ran,rfl⟩
    exact ⟨q,.returned ok slots,hit,ran,by simp [Vive.Compiler.Optimization.observed,visible_list]⟩
  · rintro ⟨q,ret,hit,ran,seen⟩
    cases ret with
    | fault => contradiction
    | returned b slots =>
      simp only [Vive.Compiler.Optimization.observed,Option.some.injEq,Prod.mk.injEq] at seen
      cases seen.1
      refine ⟨q,slots,hit,ran,?_⟩
      have eq := (visible_list q.decl slots).trans seen.2
      simpa using congrArg List.toArray eq

end ViveProofs.Renderer.Floating.Hosted
