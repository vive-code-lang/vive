-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Projection.Mask
import Vive.Core.WordDemandBounds
import ViveProofs.Renderer.Views.Storage
import Vive.C.Views.Worker.Width

/-! At a private uint32_t cell, compare the actual C value with the
    low 32 bits of its logical source word. Source descriptors and
    every formal parameter are unchanged by that projection. -/
namespace ViveProofs.Renderer.Views.Projection
open Vive Core Native Reference
open C.Views (Vars)
open ViewC.Projection
open WordDemand (narrow project projectCell stored)
variable {s : Reference.Slots} {c : C.Views.Slots} {m : Memory} {vars : Vars}

abbrev represented (vars : Vars) (s : Reference.Slots) := project (mask vars) s

@[simp] theorem size (vars : Vars) (s : Reference.Slots) : (represented vars s).size = s.size := by simp [represented,project]

@[simp] theorem stored_eq (vars : Vars) (i : Nat) (v : UInt64) :
    stored (mask vars) i v = C.Views.convert (C.Views.word32 vars i) v := by simp [stored,C.Views.convert]

theorem wide (h : C.Views.word32 vars i = false) : (represented vars s)[i]? = s[i]? := by
  simp only [represented,project,Array.getElem?_mapIdx]
  cases s[i]? with
  | none => rfl
  | some item =>
    cases item with
    | none => rfl
    | some v => cases v <;> simp [projectCell,stored,h]

theorem parameter {w : C.Views.Worker} (params : ∀ v ∈ w.params, v.word32 = false) (i : Nat) (bound : i < w.params.length) :
    (represented w.vars s)[i]? = s[i]? := by
  apply wide
  have full := params _ (List.getElem_mem bound)
  simp [C.Views.word32,C.Scalar.Worker.vars,List.getElem?_append_left bound,bound,full]

theorem projectStore (st : Storage vars.length m s c locs) (norm : C.Views.Normalized vars c) :
    Storage vars.length m (represented vars s) c locs := by
  refine ⟨by rw [size]; exact st.width,st.size,?_⟩
  intro i v h need
  simp only [represented,project,Array.getElem?_mapIdx] at h
  obtain ⟨old,got,eq⟩ := Option.map_eq_some'.mp h
  cases old with
  | none => contradiction
  | some val =>
    by_cases word : ∃ x, val = .word x
    · obtain ⟨x,rfl⟩ := word
      cases Option.some.inj eq
      have source := st.atWord got (need _ rfl)
      have exact_ := (norm source).exact
      simpa [stored_eq,exact_] using (show ∃ u, c[i]? = some (some u) ∧ Holds m (.word x) u from ⟨_,source,.word⟩)
    · have raw : projectCell (mask vars) i (some val) = some val := by
        cases val <;> try rfl
        exact (word ⟨_,rfl⟩).elim
      rw [raw] at eq
      cases Option.some.inj eq
      exact st.paired got need

abbrev ExitStore (w : C.Views.Worker) (m : Memory) (s : Reference.Slots) (c : C.Views.Slots) :=
  FrameStore w m (represented w.vars s) c

end ViveProofs.Renderer.Views.Projection
