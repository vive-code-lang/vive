-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Authored.Statements
import ViveProofs.CoreSyntax.Body.ReadStep

/-! Labels and byte-field expansion preserve visible slot
    names while the body reader emits instructions. -/
namespace ViveProofs.CoreSyntax.StorageOp.Authored
open Vive.Core
open Vive.Frontend.Body
open Result (bind_ok)

theorem line (start : Locals p) (h : appendLine resolve records p seen ln = .ok out) : Locals out.1 := by
  unfold appendLine at h
  cases content : ln.content <;> simp only [content,pure_bind] at h
  case invoke =>
    obtain ⟨_,_,h⟩ := bind_ok h
    obtain ⟨_,_,h⟩ := bind_ok h
    cases h
    exact start
  all_goals
    generalize Vive.Source.statement ln.words = pair at h
    rcases pair with ⟨_ | k,words⟩
    · obtain ⟨_,step,h⟩ := bind_ok h
      cases h; exact statement start step
    · obtain ⟨key,_,h⟩ := bind_ok h
      generalize seen.containsThenInsert key = table at h
      rcases table with ⟨present,labels⟩
      cases present <;> try contradiction
      simp only [Bool.false_eq_true,↓reduceIte,pure_bind] at h
      split at h
      · cases h; exact start
      · obtain ⟨_,step,h⟩ := bind_ok h
        cases h
        exact statement (p := {p with labels := (key,p.body.size)::p.labels}) start step

end ViveProofs.CoreSyntax.StorageOp.Authored
