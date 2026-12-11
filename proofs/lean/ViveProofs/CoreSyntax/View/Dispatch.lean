-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.View.Bank
import ViveProofs.CoreSyntax.StorageOp.Direct

/-! The main Core operation decoder dispatches the five bank
    instructions to the same reader used by the System frontend. -/
namespace ViveProofs.CoreSyntax
open Vive.Core
open Vive.Frontend (bankOperation)

def bankNames := ["save","restore","copy","views","cleanup"]

private theorem no_dot (h : name ∈ bankNames) : '.' ∉ name.toList := by
  simp only [bankNames,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem no_float {name : String} (h : '.' ∉ name.toList) : name.startsWith "fp." = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨_,src⟩ := (Text.startsWith_iff ..).mp hit
  rw [src] at h
  exact h (List.mem_append.mpr (.inl (by decide)))

theorem bank_reader (h : name ∈ bankNames) :
    Check.resolveOp p s (name :: args) =
      (do return .bank (← bankOperation (s.decl.slots.map (·.name)) (name :: args))) := by
  have ungrouped : Vive.Source.StorageOp.group? name = none := by
    cases hit : Vive.Source.StorageOp.group? name
    · rfl
    exact ((StorageOp.catalogName hit).2.2.2.2 h).elim
  have plain := no_dot h
  have dot := (Text.contains_false ..).mpr plain
  have bank : ["save","restore","copy","views","cleanup"].contains name := List.contains_iff_mem.mpr h
  cases args <;>
    simp only [Check.resolveOp,ungrouped,no_float plain,pure_bind,bind_pure,
      dot,bank,List.headD_cons,Bool.false_and,Bool.false_eq_true,if_false,if_true]

theorem resolve_bank_iff (h : name ∈ bankNames) : Check.resolveOp p s (name :: args) = .ok op ↔
    ∃ bank, BankForm (s.decl.slots.map (·.name)) (name :: args) bank ∧ op = .bank bank := by
  rw [bank_reader h,Header.bind_iff]
  simp only [bankOperation_iff,pure,Except.pure,Except.ok.injEq]
  simp [eq_comm]

theorem resolve_views_iff : Check.resolveOp p s ("views" :: name :: args) = .ok op ↔
    ∃ slot tree, Index (s.decl.slots.map (·.name)) name slot ∧ View.Form args tree ∧ op = .bank (.views slot tree) := by
  rw [resolve_bank_iff (by decide)]
  constructor
  · rintro ⟨_,bank,rfl⟩
    generalize src : "views" :: name :: args = words at bank
    cases bank <;> simp at src
    case views dst syntax_ =>
      obtain ⟨rfl,rfl⟩ := src
      exact ⟨_,_,dst,syntax_,rfl⟩
  · rintro ⟨_,_,dst,syntax_,rfl⟩
    exact ⟨_,.views dst syntax_,rfl⟩

end ViveProofs.CoreSyntax
