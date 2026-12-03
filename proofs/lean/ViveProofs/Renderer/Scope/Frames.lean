-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Scope.Frames
import ViveProofs.Renderer.Scope.Returning

/-! The parameter cells are entirely visible, including actual
    arguments passed by pointer. A containing frame allocates its
    original locals in the same order as the smaller frame. -/
namespace ViveProofs.Renderer.Scoped
open Vive.C.Scalar Vive.C.Scalar.Scoped
variable {h c : Worker} {v : View} {site : Invocation}

theorem parameter (i : Nat) (valid : i < c.params.length) : (frame h c).visible i := by
  have live : i < c.vars.length := by simp only [Worker.vars,List.length_append]; omega
  unfold frame
  split <;> simp_all

theorem address (same : Extends h c) (v : Variable) (hit : v ∈ c.vars) :
    h.address v.place = c.address v.place := by
  obtain ⟨tail,eq⟩ := same.2
  have member : v.place ∈ c.vars.map Variable.place := List.mem_map.mpr ⟨v,hit,rfl⟩
  unfold Worker.address
  simp [←eq,List.idxOf_append,member]

theorem allocation (same : Extends h c) (xs : List Int) :
    (frame h c).cut (h.storage xs) = c.storage xs := by
  funext i
  by_cases eq : h.vars = c.vars
  · simp [frame,View.cut,clip,Worker.storage,eq]
  simp only [frame,View.cut,clip,eq,↓reduceIte]
  obtain ⟨tail,eq⟩ := same.2
  by_cases live : i < c.vars.length
  · simp [frame,View.cut,clip,Worker.storage,live,←eq,List.getElem?_append_left live]
  · simp [frame,View.cut,clip,Worker.storage,live,List.getElem?_eq_none (Nat.le_of_not_gt live)]

theorem incoming (same : Extends h c) (allowed : v.Args site.args) :
    site.enter c.params (c.storage []) v.outer (v.cut s) =
      (site.enter h.params (h.storage []) v.inner s).map (frame h c).cut := by
  rw [same.1,←allocation same]
  exact enter allowed parameter

theorem suffix (same : Extends h c) (allowed : v.Args site.args) (arity : site.args.length = h.params.length) :
    site.restore v.outer (v.cut parent) ((frame h c).cut child) = v.cut (site.restore v.inner parent child) := by
  exact restore allowed fun i hi => parameter i ((arity.trans (congrArg _ same.1)) ▸ hi)

end ViveProofs.Renderer.Scoped
