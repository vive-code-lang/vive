-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.View.Form

/-! Exact acceptance and consumption of one view program. The
    production caller supplies the token count as parser fuel, which
    suffices for every derivation of the complete token stream. -/
namespace ViveProofs.CoreSyntax.View
open Vive.Memory
open Vive.Frontend.ViewSyntax

private theorem of_read (h : readView fuel words = .ok (tree,rest)) :
    ∃ xs, words = xs ++ rest ∧ Form xs tree ∧ height tree ≤ fuel := by
  induction fuel generalizing words tree rest with
  | zero => contradiction
  | succ n ih =>
    unfold readView at h
    split at h
    · contradiction
    · cases h
      exact ⟨_,rfl,.skip,by simp [height]⟩
    · simp only [Header.bind_iff,literal_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
      obtain ⟨i,at_,rfl,rfl⟩ := h
      exact ⟨_,rfl,.load at_,by simp [height]⟩
    · simp only [Header.bind_iff,literal_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
      obtain ⟨i,at_,v,value,rfl,rfl⟩ := h
      exact ⟨_,rfl,.store at_ value,by simp [height]⟩
    · simp only [Header.bind_iff,symbol_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
      rename_i k tokens same
      have eq : k = n := by omega
      rw [eq] at h
      obtain ⟨_,rfl,⟨a,after⟩,left,_,close,_,start,⟨b,tail⟩,right,_,stop,rfl,rfl⟩ := h
      obtain ⟨xs,pre,l,h₁⟩ := ih left
      obtain ⟨ys,post,r,h₂⟩ := ih right
      dsimp only at close stop
      refine ⟨_,?_,.seq l r,by simp only [height]; omega⟩
      simp [pre,close,start,post,stop,List.append_assoc]
    · simp only [Header.bind_iff,symbol_iff,region_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
      rename_i k tokens same
      have eq : k = n := by omega
      rw [eq] at h
      obtain ⟨⟨_,ls⟩,first,⟨a,after⟩,left,_,close,⟨_,rs⟩,second,⟨b,tail⟩,right,_,stop,rfl,rfl⟩ := h
      obtain ⟨x,head,xreg⟩ := region_iff.mp first
      obtain ⟨xs,pre,l,h₁⟩ := ih left
      obtain ⟨y,mid,yreg⟩ := region_iff.mp second
      obtain ⟨ys,post,r,h₂⟩ := ih right
      dsimp only at close stop pre post
      refine ⟨_,?_,.fork xreg l yreg r,by simp only [height]; omega⟩
      simp [head,pre,close,mid,post,stop,List.append_assoc]
    · contradiction

theorem readView_iff : readView fuel words = .ok (tree,rest) ↔
    ∃ xs, words = xs ++ rest ∧ Form xs tree ∧ height tree ≤ fuel := by
  refine ⟨of_read,?_⟩
  rintro ⟨xs,rfl,h,fits⟩
  exact h.read fits rest

theorem complete_iff : readView words.length words = .ok (tree,[]) ↔ Form words tree := by
  rw [readView_iff]
  simp only [List.append_nil]
  exact ⟨fun ⟨_,rfl,h,_⟩ => h, fun h => ⟨_,rfl,h,h.height_le⟩⟩

end ViveProofs.CoreSyntax.View
