-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Generation
import ViveProofs.Effects.Authority

/-! Each published function retains the lexical binding map of its own inference run through template specialization. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open Persistence (signature)
open ViveProofs.Effects (bodyView CheckedEffects)
open ViveProofs.Effects.Generation (Derivation)

private theorem emitted (read : Reads (Instances.emit plan ts row) q fn z) :
    fn.decl = row.work.decl ∧ fn.path = row.work.path ∧ fn.origins = row.origins := by
  unfold Instances.emit at read
  obtain ⟨_,_,out,done⟩ := (reads_bind ..).mp read
  cases done
  have matched := Effects.Generation.finish_row out
  have saved := finished out
  exact ⟨matched.decl,matched.path,saved⟩

structure Generated (fn : CheckedFunction) where
  row : Inferred
  initial : Problem
  final_ : Problem
  generated : Reads (Elaboration.infer row.work) initial row final_
  decl : fn.decl = row.work.decl
  path : fn.path = row.work.path
  shape : fn.decl.value = .function row.work.function
  origins : fn.origins = row.origins

def Generated.formals (g : Generated fn) := names (signature g.initial g.row.work)

theorem Generated.edges (g : Generated fn) : accounted (Source g.formals g.row.work.function) fn.origins := by
  rw [g.origins]
  exact inferred g.generated

theorem derivation (h : Derivation row f) (eq : bodyView f = bodyView g) : Nonempty (Generated g) := by
  obtain ⟨q,z,run⟩ := h.infer
  obtain ⟨plan,ts,_,_,_,out⟩ := h.emit
  obtain ⟨decl,path,src⟩ := emitted out
  have target : g.decl = row.work.decl := (congrArg CheckedFunction.decl eq.symm).trans decl
  exact ⟨⟨row,q,z,run,target,(congrArg CheckedFunction.path eq.symm).trans path,target ▸ h.shape,
    (congrArg CheckedFunction.origins eq.symm).trans src⟩⟩

theorem prepared (ok : checkPrepared units env ext pub = .ok out) (member : f ∈ out.functions) : Nonempty (Generated f) := by
  obtain ⟨_,h⟩ := ((Effects.Generation.check_prepared ok).1.seeded f member).derivation
  exact derivation h rfl

theorem checked (ok : checkProgram units env = .ok out) (member : f ∈ out.functions) : Nonempty (Generated f) := by
  obtain ⟨_,_,ok⟩ := Vive.Core.Result.bind_ok ok
  exact prepared ok member

theorem admitted (proof : CheckedEffects units exports mod) (member : f ∈ mod.functions) : Nonempty (Generated f) := by
  obtain ⟨_,_,same,via⟩ := proof.derivation f member
  exact derivation via same

theorem frontend (run : Frontend.admit graph provider opts = .ok front) (member : f ∈ front.checked.functions) :
    Nonempty (Generated f) := admitted (Effects.frontend_effects run) member

/-- A retained origin in any emitted checked function is justified
    by its input formals or by a lexical path in that function's
    source statements. This includes instantiated template bodies. -/
theorem frontend_origin (run : Frontend.admit graph provider opts = .ok front) (member : f ∈ front.checked.functions)
    (use : f.origins[k]? = some t) : ∃ g : Generated f, Source g.formals g.row.work.function k t := by
  obtain ⟨g⟩ := frontend run member
  exact ⟨g,g.edges k t use⟩

end ViveProofs.Inference.Origins
