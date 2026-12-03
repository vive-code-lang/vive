-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.View.Parse

/-! Exact arity and operand binding for the System bank instructions.
    A views instruction consumes a complete recursive program. -/
namespace ViveProofs.CoreSyntax
open Vive.Core.IR (Bank)
open Vive.Frontend

inductive BankForm (slots : List String) : List String → Bank → Prop where
  | cleanup : BankForm slots ["cleanup"] .cleanup
  | copy (dst : Index slots dest i) (from_ : Argument slots a x) (src : Index slots source j)
      (offset : Argument slots b y) (size : Argument slots count z) :
      BankForm slots ["copy",dest,a,source,b,count] (.copy i x j y z)
  | save (dst : Index slots dest i) (value : Argument slots raw x) : BankForm slots ["save",dest,raw] (.save i x)
  | restore (dst : Index slots dest i) (src : Index slots source j) :
      BankForm slots ["restore",dest,source] (.restore i j)
  | views (dst : Index slots dest i) (program : View.Form words p) : BankForm slots ("views" :: dest :: words) (.views i p)

theorem BankForm.read (h : BankForm slots words op) : bankOperation slots words = .ok op := by
  cases h with
  | cleanup => rfl
  | copy dst a src b n =>
    simp [bankOperation,nameIndex_iff.mpr dst,nameIndex_iff.mpr src,wordArg_iff.mpr a,
      wordArg_iff.mpr b,wordArg_iff.mpr n,bind,Except.bind,pure,Except.pure]
  | save dst v =>
    simp [bankOperation,nameIndex_iff.mpr dst,wordArg_iff.mpr v,bind,Except.bind,pure,Except.pure]
  | restore dst src =>
    simp [bankOperation,nameIndex_iff.mpr dst,nameIndex_iff.mpr src,bind,Except.bind,pure,Except.pure]
  | views dst program =>
    simp [bankOperation,nameIndex_iff.mpr dst,View.complete_iff.mpr program,bind,Except.bind,pure,Except.pure]

theorem bankOperation_iff : bankOperation slots words = .ok op ↔ BankForm slots words op := by
  refine ⟨?_,BankForm.read⟩
  intro read
  unfold bankOperation at read
  dsimp only at read
  split at read
  · simp only [Header.bind_iff,nameIndex_iff,wordArg_iff,pure,Except.pure,Except.ok.injEq] at read
    obtain ⟨_,d,_,a,_,s,_,b,_,n,rfl⟩ := read
    exact .copy d a s b n
  · cases read; exact .cleanup
  · simp only [Header.bind_iff,nameIndex_iff,wordArg_iff,pure,Except.pure,Except.ok.injEq] at read
    obtain ⟨_,d,_,a,rfl⟩ := read
    exact .save d a
  · simp only [Header.bind_iff,nameIndex_iff,pure,Except.pure,Except.ok.injEq] at read
    obtain ⟨_,d,_,s,rfl⟩ := read
    exact .restore d s
  · rw [Header.bind_iff] at read
    obtain ⟨⟨tree,rest⟩,parse,done⟩ := read
    cases rest with
    | nil =>
      simp [Header.bind_iff,nameIndex_iff,pure,Except.pure] at done
      obtain ⟨_,d,rfl⟩ := done
      exact .views d (View.complete_iff.mp parse)
    | cons _ _ => cases done
  · cases read

theorem bank_views_iff : bankOperation slots words = .ok (.views i program) ↔
    ∃ owner args, words = "views" :: owner :: args ∧ Index slots owner i ∧ View.Form args program := by
  rw [bankOperation_iff]
  constructor
  · intro h
    cases h with
    | views owner form => exact ⟨_,_,rfl,owner,form⟩
  · rintro ⟨_,_,rfl,h,f⟩; exact .views h f

end ViveProofs.CoreSyntax
