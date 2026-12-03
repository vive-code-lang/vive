-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Statement
import Std.Data.HashSet.Lemmas

/-! Admission of a single label before its statement is lowered. The
    membership check uses exactly the previously declared source labels. -/
namespace ViveProofs.CoreSyntax.Body
open Vive.Core
open Vive.Source (statement)
open Vive.Frontend.Body
open Std (HashSet)

def addName (seen : HashSet String) : Option String → HashSet String
  | none => seen
  | some name => seen.insert name

def setLabel (p : Proc) : Option String → Proc
  | none => p
  | some name => {p with labels := (name,p.body.size) :: p.labels}

@[simp] theorem setLabel_body (p label) : (setLabel p label).body = p.body := by cases label <;> rfl

@[simp] theorem setLabel_header (p label) : header (setLabel p label) = header p := by cases label <;> rfl

/-- The complete label and instruction effects of reading one body line. -/
structure Progress (p : Proc) (seen : HashSet String) (label : Option String)
    (q : Proc) (next : HashSet String) : Prop where
  valid : ∀ name, label = some name → Header.Name name ∧ seen.contains name = false
  index : next = addName seen label
  emitted : Expansion (setLabel p label) q

theorem Progress.unmarked (e : Expansion p q) : Progress p seen none q seen :=
  ⟨by simp,rfl,e⟩

theorem Progress.marked (known : Header.Name name) (fresh : seen.contains name = false)
    (e : Expansion {p with labels := (name,p.body.size) :: p.labels} q) :
    Progress p seen (some name) q (seen.insert name) :=
  ⟨by simp [known,fresh],rfl,e⟩

theorem appendLine_progress (h : appendLine resolve records p seen line = .ok (q,next)) :
    Progress p seen (writtenLabel line) q next := by
  unfold appendLine at h
  cases content : line.content with
  | invoke c =>
    have label : writtenLabel line = none := by
      simp only [writtenLabel,Line.words,content,Vive.Source.Instruction.words,
        statement_plain (w := "call") (by decide)]
    rw [label]
    simp only [content] at h
    obtain ⟨_,_,h⟩ := Result.bind_ok h
    obtain ⟨_,_,h⟩ := Result.bind_ok h
    cases h
    exact .unmarked (Expansion.push ..)
  | text words =>
    simp only [content,pure_bind] at h
    cases label : statement line.words with
    | mk name tail =>
      rw [writtenLabel,label]
      simp only [label] at h
      cases name with
      | none =>
        obtain ⟨_,stmt,h⟩ := Result.bind_ok h
        cases h
        exact .unmarked (appendStatement_expands stmt)
      | some raw =>
        obtain ⟨chosen,id,after_⟩ := Result.bind_ok h
        obtain ⟨valid,e⟩ := Header.identifier_iff.mp id
        rw [e] at after_
        simp only [HashSet.containsThenInsert_fst, HashSet.containsThenInsert_snd] at after_
        split at after_
        · cases after_
        · rename_i no
          split at after_
          · cases after_
            exact .marked valid (Bool.eq_false_iff.mpr no) (.refl _)
          · obtain ⟨_,stmt,h⟩ := Result.bind_ok after_
            cases h
            exact .marked valid (Bool.eq_false_iff.mpr no) (appendStatement_expands stmt)

end ViveProofs.CoreSyntax.Body
