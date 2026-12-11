-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Resolver.Generated

/-! Exact dispatcher semantics of the elaborator's synthetic
    loan and synchronization commands. -/
namespace ViveProofs.CoreSyntax.StorageOp.Generated
open Vive.Core
open Check (resolveOp resolveKeyOrWordOp)

private theorem refused (h : Tag k) : resolveKeyOrWordOp p s (k::args) = .ok op ↔ False := by
  rw [Key.resolve_iff]
  apply iff_false_intro
  intro yes
  obtain ⟨_,_,e,t⟩ := Key.tagged yes
  cases e; exact h.facts.2.1 t

theorem checked_iff (h : Tag k) : resolveOp p s (k::args) = .ok op ↔ Meaning p.records s (k::args) op := by
  rw [h.facts.1.ordinary]
  have outside : Vive.Source.StorageOp.group? k = none := by
    simp only [Tag,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  simp only [Check.resolveOrdinaryOp,List.headD_cons,outside]
  select_cases Meaning via Meaning.match_1 with h on k
  all_goals try rw [refused h]
  all_goals try rw [←transfer_iff]
  all_goals try rfl
  all_goals simp only [Octets,pure_bind,refused_bind,require,lends_iff,Header.bind_iff,Types.each_iff,
    SystemOp.Place,pure,Except.pure,Except.ok.injEq,exists_and_left]
  all_goals first | rfl | simp [emit,grant_eq,←apply_ite Except.ok,bind,Except.bind] <;> rfl

theorem read (h : Meaning p.records s ws op) : resolveOp p s ws = .ok op := by
  obtain ⟨_,_,rfl,t⟩ := tagged h
  exact (checked_iff t).mpr h

end ViveProofs.CoreSyntax.StorageOp.Generated
