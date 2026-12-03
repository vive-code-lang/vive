-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Direct

/-! Recover the physical declaration category from a worker that
    reads an ordinary procedure body. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Core
open Vive.Core.Syntax (RawProc)
open Vive.Source (Declaration)
open Vive.Frontend.Inputs (classify worker importItem)

private theorem proc (h : (ws : List String).head? = some "proc") : ∃ tail, ws = "proc"::tail := by
  cases ws <;> simp_all

theorem physical (h : (d : Declaration).words.head? = some "proc") : Physical d.header.words := by
  unfold Declaration.words at h
  split at h
  · rename_i ws eq
    obtain ⟨_,rfl⟩ := proc h
    rw [eq]
    exact .local_
  · rename_i ws eq
    obtain ⟨_,rfl⟩ := proc h
    rw [eq]
    exact .policy
  · obtain ⟨_,eq⟩ := proc h
    rw [eq]
    exact .exported

private theorem table_special (h : RawProc.table line priv args = .ok r) : r.tableWidth ≠ none := by
  unfold RawProc.table at h
  split at h
  · repeat' obtain ⟨_,_,h⟩ := Result.bind_ok h
    cases h
    simp
  · cases h

private theorem ambient_special (h : RawProc.ambient line name spelling expr = .ok r) : r.nativeLeaf ≠ none := by
  unfold RawProc.ambient at h
  repeat' obtain ⟨_,_,h⟩ := Result.bind_ok h
  cases h
  simp

private theorem asm_special (h : RawProc.assembly line args body = .ok r) : r.nativeLeaf ≠ none := by
  unfold RawProc.assembly at h
  split at h
  · repeat' obtain ⟨_,_,h⟩ := Result.bind_ok h
    dsimp only at h
    split at h
    · cases h
    · repeat' obtain ⟨_,_,h⟩ := Result.bind_ok h
      cases h
      simp
  · cases h

private theorem not_import (h : importItem loc dep = .ok (.proc raw)) : False := by
  unfold importItem at h
  cases e : Vive.Std.Library.resolve dep <;> simp only [e,pure_bind] at h
  · split at h <;> cases h
  · cases h

private theorem specialized (h : worker file d = .ok raw) (direct : Direct raw) (args : raw.mapArgs = none) : False := by
  obtain ⟨_,table,method,leaf⟩ := direct
  unfold worker at h
  dsimp only at h
  split at h
  case h_1 | h_2 => cases h; cases args
  case h_3 | h_4 =>
    obtain ⟨_,r,h⟩ := Result.bind_ok h
    cases h
    exact table_special (problem_iff.mp r) table
  case h_5 => exact ambient_special (problem_iff.mp h) leaf
  case h_6 =>
    obtain ⟨_,raw,h⟩ := Result.bind_ok h
    cases h
    exact asm_special (problem_iff.mp raw) leaf
  case h_7 | h_8 => obtain ⟨_,_,h⟩ := Result.bind_ok h; cases h; cases leaf
  case h_9 | h_10 => cases h; cases method
  case h_11 => cases h

theorem classified_direct (h : classify file d = .ok (.proc raw)) (direct : Direct raw) (args : raw.mapArgs = none) :
    Physical d.header.words := by
  unfold classify at h
  dsimp only at h
  split at h
  · exact physical (beq_iff_eq.mp (by assumption))
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  split at h
  · cases h
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  split at h
  all_goals first
    | cases h
    | exact (not_import h).elim
    | (obtain ⟨_,make,h⟩ := Result.bind_ok h; cases h; exact (specialized make direct args).elim)

theorem Emits.physical (h : Emits v file d p) (fault : ContainsFault p) : Physical d.header.words := by
  obtain ⟨root,raw,input,exp,run⟩ := h
  have regular := fault_direct run fault
  obtain ⟨args,rfl⟩ := exp.direct regular
  exact classified_direct input regular args

end ViveProofs.CoreSyntax.Linked
