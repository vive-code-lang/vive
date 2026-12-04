-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Original.Instruction
import ViveProofs.CoreSyntax.Body.Progress
import ViveProofs.CoreSyntax.StorageOp.Authored.Tokens

/-! Select a labeled or unlabeled physical statement. Its label
    remains in the address table and its payload occupies one PC. -/
namespace ViveProofs.CoreSyntax.StorageOp.Original
open Vive.Core
open Vive.Source (statement)
open Vive.Frontend.Body (appendLine)

theorem parts (h : statement ws = (label,args)) : (label.map (· ++ ":")).toList ++ args = ws := by
  cases Body.statement_iff.mp h with
  | empty | unmarked => rfl
  | @marked w n tail mark =>
    have eq : n ++ ":" = w := String.ext mark.symm
    simp [eq]

theorem words (h : Authored.Words ws) : Authored.Words (statement ws).2 := by
  have e := parts (show statement ws = ((statement ws).1,(statement ws).2) from rfl)
  intro x m
  exact h _ (e ▸ List.mem_append_right _ m)

theorem append (text : ln.content = .text ln.words) (raw : Literal (statement ln.words).2)
    (run : appendLine resolve rs p seen ln = .ok (q,next)) : q.body = p.body.push (Body.command ln) := by
  unfold appendLine at run
  simp only [text,pure_bind] at run
  unfold Body.command
  generalize e : statement ln.words = op at run raw ⊢
  rcases op with ⟨_ | name,ws⟩
  · have same : ws = ln.words := parts e
    subst ws
    obtain ⟨_,cmd,run⟩ := Result.bind_ok run
    cases run
    have ok := pushed raw cmd
    simp only [←text]
    exact ok
  · obtain ⟨k,_,run⟩ := Result.bind_ok run
    generalize seen.containsThenInsert k = table at run
    rcases table with ⟨present,labels⟩
    cases present <;> try contradiction
    simp only [Bool.false_eq_true,↓reduceIte,pure_bind] at run
    have no : ws.isEmpty = false := List.isEmpty_eq_false_iff.mpr raw.1
    simp only [no,Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨_,cmd,run⟩ := Result.bind_ok run
    cases run
    have ok := pushed (ln := {ln with content := .text ws}) raw cmd
    exact ok

end ViveProofs.CoreSyntax.StorageOp.Original
