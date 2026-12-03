-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Operations.Syntax
import ViveProofs.Parser.Cursor

/-! Terminal structure. A checked terminal sequence consists of
ordinary actions followed by exactly one return or transfer. Nested
continuations require it at the syntax stage. -/
namespace ViveProofs.Parser.Operations

open Vive.Surface.Operations (Action)
open Vive.Surface.Operations.Reader (terminal checkEnd nestedAction)

inductive Finished : List Action → Prop
  | last (end_ : terminal a) : Finished [a]
  | next (live : ¬ terminal a) (rest : Finished xs) : Finished (a :: xs)

theorem Finished.terminal_once (h : Finished xs) : (xs.filter terminal).length = 1 := by
  induction h <;> simp_all

theorem Finished.first (h : Finished xs) : ∃ i, xs.findIdx? terminal = some i ∧ xs.length ≤ i+1 := by
  induction h with
  | last yes => exact ⟨0,by simp [yes],by simp⟩
  | next no _ ih =>
    obtain ⟨i,hit,bound⟩ := ih
    exact ⟨i+1,by simp [hit,no],by simp; omega⟩

private theorem of_first {xs : List Action} (found : xs.findIdx? terminal = some i) (last : xs.length ≤ i+1) :
    Finished xs := by
  induction xs generalizing i with
  | nil => simp at found
  | cons a xs ih =>
    rw [List.findIdx?_cons] at found
    split at found
    · rename_i yes
      cases Option.some.inj found
      have empty : xs = [] := by simpa using last
      subst xs; exact .last yes
    · rename_i no
      cases e : xs.findIdx? terminal with
      | none => simp [e] at found
      | some j =>
        simp [e] at found
        exact .next no (ih e (by simp at last; omega))

private theorem finished_iff (xs : Array Action) :
    Finished xs.toList ↔ ∃ i, xs.findIdx? terminal = some i ∧ xs[i+1]? = none := by
  have eq := List.findIdx?_toArray terminal xs.toList
  rw [Array.toArray_toList] at eq
  simp only [eq,Array.getElem?_eq_none_iff,← Array.length_toList]
  exact ⟨Finished.first,fun ⟨_,hit,bound⟩ => of_first hit bound⟩

def Ending (lexical nested : Bool) (xs : Array Action) : Prop :=
  (lexical = true → xs ≠ #[]) ∧ (lexical = false → nested = true ∨ xs.any nestedAction → Finished xs.toList)

theorem end_iff {a : Unit} : Reads (checkEnd lex nested xs close) s a t ↔ Ending lex nested xs ∧ s = t := by
  cases a
  unfold Ending checkEnd
  rw [finished_iff]
  cases lex with
  | true => simp [reads_ite]
  | false =>
    cases idx : xs.findIdx? terminal with
    | none => simp [reads_ite,idx]
    | some i =>
      cases found : xs[i+1]? with
      | none =>
        have end_ := Array.getElem?_eq_none_iff.mp found
        simp [reads_ite,idx,found,end_]
      | some v =>
        have inside : ¬xs.size ≤ i+1 := by intro h; rw [Array.getElem?_eq_none h] at found; cases found
        simp [reads_ite,idx,found,inside]

end ViveProofs.Parser.Operations
