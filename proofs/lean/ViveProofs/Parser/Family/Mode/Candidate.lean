-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Mode.Leading
import ViveProofs.Packages.Enumeration
import ViveProofs.Text.Trim

/-! Every arithmetic directive after substitution came from a
    candidate template row. This justifies the prepass's shortcut
    under all parameter and value arrays, including empty values. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (arithmeticMode?)
open Vive.Surface.Frame.Substitution (environment text)
open Vive.Surface.Frame.Template (nameChar)
open Vive.Surface.Frame.StaticBlock (candidate)
open Diagnostics.Substitution (identifier)

namespace Mode

private theorem white (h : c.isWhitespace) : ¬identifier c := by
  simp only [Char.isWhitespace,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rcases h with ((rfl|rfl)|rfl)|rfl <;> decide

private theorem after_ (h : Directive.Gap tail) : tail.takeWhile identifier = [] := by
  rcases h with space | ⟨_,rfl⟩
  · cases tail with
    | nil => rfl
    | cons c cs => have no := white (c:=c) space; simp [no]
  · rfl

private theorem spelling (h : Selects row m) : row.toList.takeWhile identifier = keyword.toList := by
  obtain ⟨tail,eq,rest⟩ := h.1
  have chars : ∀ c ∈ keyword.toList, identifier c := by decide
  rw [eq,List.takeWhile_append_of_pos chars,after_ rest,List.append_nil]

private theorem in_keys {names values : Array String} (h : ((environment names values)[key]?).isSome) :
    names.contains key := by
  obtain ⟨v,hit⟩ := Packages.table_has.mp h
  exact Array.contains_iff_mem.mpr (Array.mem_toList.mp (List.of_mem_zip (List.mem_filter.mp hit).1).1)

private theorem possible (shown : Selects (String.mk (rendered (environment names values) chars)) mode) :
    let stem := chars.takeWhile identifier
    chars.head? = some '{' ∨ (stem ≠ [] ∧ (names.contains (String.mk stem) ∨ keyword.startsWith (String.mk stem))) := by
  have hit : (rendered (environment names values) chars).head? = some 'a' := by
    obtain ⟨rest,eq,_⟩ := shown.1
    exact congrArg List.head? eq
  rcases leading hit with brace | ⟨ne,bound | ⟨rest,head⟩⟩
  · exact .inl brace
  · exact .inr ⟨ne,.inl (in_keys bound)⟩
  · have word_ := spelling shown
    change (rendered (environment names values) chars).takeWhile identifier = _ at word_
    have good : ∀ c ∈ chars.takeWhile identifier, identifier c := List.all_eq_true.mp List.all_takeWhile
    rw [←head,List.takeWhile_append_of_pos good] at word_
    exact .inr ⟨ne,.inr ((Text.startsWith_iff ..).mpr ⟨_,word_.symm⟩)⟩

theorem candidate_of_emission (got : arithmeticMode? (text row (environment names values)).toSubstring = some mode) :
    candidate names row := by
  rw [selects_iff,text_eq] at got
  rcases possible got with brace | ⟨live,body⟩
  · have first : row.front = '{' := by
      obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp brace
      exact (eq ▸ Text.Suffix.start row).char
    simp [candidate,first]
  · have same : row.takeWhile nameChar = String.mk (row.toList.takeWhile identifier) := Text.takeWhile _ _
    have ne : (row.takeWhile nameChar).isEmpty = false := by rw [same,Text.filled]; exact live
    simp only [candidate,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true']
    right
    refine ⟨by simpa using ne,?_⟩
    rw [same]
    exact body

end Mode

end ViveProofs.Parser.Family
