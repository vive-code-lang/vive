-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Specialize

/-! Map specialization follows the complete Cartesian product of
    domains. Its size equals the product of the selected domain
    lengths; each resulting name has a valid template spelling. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (LayoutSet layoutInstances)
open Header (bind_iff)
open Types (Each each_iff)

def Instances (sets : List LayoutSet) (n i o : String) (xs : List Instance) :=
  ∃ ps, Params sets [] [i,o] ps ∧ Each (Variant n i o) (grid ps) xs

theorem instances_iff : layoutInstances sets n i o = .ok xs ↔ Instances sets n i o xs := by
  simp only [layoutInstances,bind_iff,choices_iff,each_iff]
  constructor
  · rintro ⟨_,⟨ps,params,rfl⟩,all⟩
    exact ⟨ps,params,all.imp (fun _ _ _ h => specialize_iff.mp h)⟩
  · rintro ⟨ps,params,all⟩
    exact ⟨_,⟨ps,params,rfl⟩,all.imp (fun _ _ _ h => specialize_iff.mpr h)⟩

theorem sizes (e : Each r xs ys) : xs.length = ys.length := by
  induction e <;> simp_all

theorem Instances.count (h : Instances sets n i o xs) : ∃ ps, Params sets [] [i,o] ps ∧ xs.length = Maps.count ps :=
  let ⟨ps,params,e⟩ := h
  ⟨ps,params,(sizes e).symm.trans (grid_length ps)⟩

theorem Instances.nonempty (h : Instances sets n i o xs) (declared : Domains sets) : xs ≠ [] := by
  obtain ⟨_,params,len⟩ := h.count
  have pos := params.size declared
  rintro rfl
  simp at len; omega

theorem Instances.lexical (h : Instances sets n i o xs) (declared : Domains sets) :
    ValidTemplate n ∧ Operand i ∧ Operand o := by
  have exists_ := h.nonempty declared
  obtain ⟨ps,inputs,e⟩ := h
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨c,m,ren,id,shape⟩ := e.right (show x ∈ x::xs from .head _)
    have used := inputs.named declared m
    have emit := (ren.spelling used).mp (unmarked id)
    rcases shape with ⟨rfl,s,_⟩ | ⟨_,_,a,b,_⟩
    · exact ⟨emit,.raw inplace_name,inputs.operand declared (by simp) s m⟩
    · exact ⟨emit,inputs.operand declared (by simp) a m,inputs.operand declared (by simp) b m⟩

end ViveProofs.CoreSyntax.Physical.Maps
