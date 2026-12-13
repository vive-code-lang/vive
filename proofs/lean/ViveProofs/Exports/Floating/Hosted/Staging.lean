-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Hosted.Optimized
import ViveProofs.Exports.Floating.Hosted.Source

/-!
# Result-slot correspondence through provider optimization

The public adapter's result occupies one of the observed parameter
positions. Projection into the optimizer's observation preserves
that position and its type. An optimized worker therefore has
exactly the same staged results and final host states as its
selected source, for the same positional arguments.
-/

namespace ViveProofs.Exports.Floating.Hosted

open Vive.Core Reference
open Renderer.Floating.Hosted (Environment SourceRun visible visible_at comparison)
open Renderer.Floating.Flow (columns)
open Vive.Compiler.RenderedFloating.Hosted (Comparison PublicComparison)

variable {p q : Checked} {proc : CheckedProc} {env : Environment p σ}
variable {xs : List Datum}

theorem at_result (found : p.findProc? name = some proc) (inside : i < proc.decl.args.length) :
    WorkerResult p proc i policy env m xs st v final ↔
      ∃ ok values, SourceRun p name policy env (slots xs) m st ok values final ∧ Staged i values ok v := by
  constructor
  · rintro ⟨ok,x,ran,post⟩
    exact ⟨ok,visible proc.decl x,⟨proc,x,found,ran,rfl⟩,post.copy (visible_at inside).symm⟩
  · rintro ⟨ok,_,⟨q,x,hit,ran,rfl⟩,post⟩
    cases Option.some.inj (found.symm.trans hit)
    exact ⟨ok,x,ran,post.copy (visible_at inside)⟩

theorem staging (c : Comparison p q root proc) (found : q.findProc? root = some proc) (bound : n < proc.decl.args.length)
    (args : Renderer.Floating.Hosted.Arguments c (slots xs)) :
    WorkerResult p c.original n policy env m xs state v final ↔
      WorkerResult q proc n policy (env.restrict c.providers) m xs state v final := by
  have prev : n < c.original.decl.args.length := by rw [columns c.parameters]; exact bound
  rw [at_result c.selected prev,at_result found bound]
  simp only [comparison c args]

abbrev Original (c : PublicComparison p name product) := Accepted c.proof.original.decl c.artifact.call.arity

theorem admissible {c : PublicComparison p name product} (h : Original c xs) :
    Legal c.artifact.call xs ∧ Renderer.Floating.Hosted.Arguments c.proof (slots xs) :=
  ⟨accepted_of c.proof.parameters h,supplied_modes ((same_modes c.proof.parameters).trans c.artifact.call.signature.modes) h⟩

theorem expected_iff (c : PublicComparison p name product) (h : Original c xs) :
    SourceResult p name c.artifact.call.arity policy env m xs dst caller admitted_ st out final ↔
      SourceResult c.target name c.artifact.call.arity policy (env.restrict c.proof.providers) m xs dst caller admitted_ st out final := by
  have hit := c.artifact.call.image.selected
  have bound := (List.getElem?_eq_some_iff.mp c.artifact.call.signature.last).1
  have args := (admissible h).2
  unfold SourceResult
  simp only [c.proof.selected,hit,Option.some.injEq,exists_eq_left',Expected,staging c.proof hit bound args]

end ViveProofs.Exports.Floating.Hosted
