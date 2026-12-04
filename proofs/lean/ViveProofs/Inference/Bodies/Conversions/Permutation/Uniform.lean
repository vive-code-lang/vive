-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Permutation.Selected
import ViveProofs.Inference.Bodies.Group.Decomposition

/-! After localizing default selection, the shared
    solver's criterion requires one permitted trace
    per procedure among all selected group worlds. -/
namespace ViveProofs.Inference.Bodies.Conversions.Permutation
open Vive.Surface Vive.Surface.Elaboration Unification

open Groups (Law language Admissible)

private theorem all : (∃ ds, Uses rule w ws ds) ↔ ∀ a ∈ ws, ∃ ds, Body rule a w ds := by
  constructor
  · rintro ⟨_,hs,j⟩ a mem
    obtain ⟨h,d,entry⟩ := Groups.all.mp ⟨hs,_,j⟩ a mem
    exact ⟨d,h,entry⟩
  · intro h
    have each_ := Groups.all.mpr (fun a m => let ⟨ds,hs,x⟩ := h a m; ⟨hs,ds,x⟩)
    obtain ⟨hs,ds,r⟩ := each_
    exact ⟨ds,hs,r⟩

def product (rule : Law) : Group.Decomposition := ⟨Body rule,Uses rule,start,next,all⟩

theorem Regular.lengths (h : Regular rule) : (product rule).Regular base ws := by
  rintro _ _ _ _ _ _ _ _ ⟨_,x⟩ ⟨_,y⟩
  exact (h.size x y).2

def Uniform (base : World → Prop) (rule : Law) (env : TypeEnv) (ws : List Work) :=
  (product (chosenRule base rule ws)).Uniform base env ws

theorem per_body (h : Regular rule) : Admissible base (language rule ws) env ↔ Uniform base rule env ws :=
  (valid_iff h).trans ((product _).per_body h.screened.lengths)

def Members (xs ys : List Work) := ∀ a, a ∈ xs ↔ a ∈ ys

theorem total_same (h : Members xs ys) : Total base rule xs = Total base rule ys := by
  unfold Members at h
  funext w; simp only [Total,each,h]

theorem raw_same (h : Members xs ys) : Groups.Raw base (language rule xs) = Groups.Raw base (language rule ys) := by
  rw [raw_iff,raw_iff,total_same h]

theorem chosen_same (h : Members xs ys) : chosenRule base rule xs = chosenRule base rule ys := by
  unfold chosenRule
  rw [total_same h]

theorem typed_same (h : Members xs ys) (reg : Regular rule) :
    Groups.Typed base (language rule xs) = Groups.Typed base (language rule ys) := by
  rw [typed_iff reg,typed_iff reg,chosen_same h,total_same h]

theorem uniform_same (h : Members xs ys) : Uniform base rule env xs ↔ Uniform base rule env ys := by
  unfold Uniform
  rw [chosen_same h]
  unfold Members at h
  simp only [Group.Decomposition.Uniform,Group.Decomposition.Whole,h]

theorem admissible_same (h : Members xs ys) (reg : Regular rule) :
    Admissible base (language rule xs) env ↔ Admissible base (language rule ys) env := by
  rw [per_body reg,per_body reg,uniform_same h]

end ViveProofs.Inference.Bodies.Conversions.Permutation
