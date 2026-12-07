-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical
import ViveProofs.Parser.Layout.Static.Sites

/-! The anonymous block adds at most one marker, located at the
    beginning of the selected last row. Every operand keeps its site. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
open Frame.Logical (Header)
namespace Terminal
open Frame.Logical.Terminal

def Selected (h : Header) (ts : Array Token) (i : Nat) :=
  h.outputs.any (·.name == Frame.anonymousResult) = true ∧ 1 < ts.size ∧
    rowStart ts (ts.size-1-1) = i ∧ ts[i]!.column = ts[0]!.column ∧ value ts i (ts.size-1) = true

theorem start_iff : start? ts = some i ↔ 1 < ts.size ∧
    rowStart ts (ts.size-1-1) = i ∧ ts[i]!.column = ts[0]!.column ∧ value ts i (ts.size-1) = true := by
  unfold start?
  by_cases live : 1 < ts.size
  · simp [guard,live,Alternative.failure]
    split <;> simp_all <;> grind
  · simp [guard,live,Alternative.failure]

private theorem earlier (ts : Array Token) (j : Nat) : rowStart ts j ≤ j := by
  rw [rowStart]
  split
  · have := earlier ts (j-1)
    omega
  · exact Nat.le_refl _
termination_by j
decreasing_by simp_all; omega

theorem Selected.before (s : Selected h ts i) : i+1 < ts.size := by
  obtain ⟨_,live,rfl,_⟩ := s
  have := earlier ts (ts.size-1-1)
  omega

def spelling (ts : Array Token) (i : Nat) :=
  ts.toList.take i ++ ts[i]!.toSite.token "return" :: ts.toList.drop i

theorem inserted (live : i < ts.size) : (insert ts i).toList = spelling ts i := by
  have found : 0 < (ts.extract i ts.size).size := by simp; omega
  have token : (ts.extract i ts.size)[0]! = ts[i]! := by
    rw [getElem!_pos (ts.extract i ts.size) 0 found, Array.getElem_extract, getElem!_pos ts i live]
    rfl
  unfold Frame.Logical.Terminal.insert result spelling
  rw [token]
  simp [List.extract_eq_drop_take]
  apply List.take_of_length_le
  simp

inductive Indented (h : Header) (ts : Array Token) : Array Token → Prop
  | plain (absent : ∀ i, ¬Selected h ts i) : Indented h ts ts
  | result (at_ : Selected h ts i) (placed : written.toList = spelling ts i) : Indented h ts written

theorem indent_iff (h : Header) (ts : Array Token) : h.indented ts = written ↔ Indented h ts written := by
  constructor
  · intro eq; subst written
    unfold Header.indented
    split
    · rename_i yes
      unfold mark
      split
      · rename_i no
        apply Indented.plain
        intro i ⟨_,cond⟩
        have := start_iff.mpr cond
        simp [no] at this
      · rename_i i hit
        have cond : Selected h ts i := ⟨yes,start_iff.mp hit⟩
        exact .result cond (inserted (by have := cond.before; omega))
    · rename_i absent
      exact .plain (fun _ sel => absent sel.1)
  · intro r
    cases r with
    | plain absent =>
      unfold Header.indented mark
      split
      · rename_i yes
        cases e : start? written with
        | none => rfl
        | some i => exact (absent i ⟨yes,start_iff.mp e⟩).elim
      · rfl
    | result cond placed =>
      simp only [Header.indented,cond.1,↓reduceIte,mark,start_iff.mpr cond.2]
      apply Array.toList_inj.mp
      exact (inserted (by have := cond.before; omega)).trans placed.symm

theorem Indented.sites (r : Indented h ts written) :
    Static.Traced ts.toList written.toList ∧ written.back? = ts.back? := by
  cases r with
  | plain => exact ⟨.refl,rfl⟩
  | @result i _ cond placed =>
    have live : i < ts.size := by have := cond.before; omega
    have member : ts[i]! ∈ ts.toList := by
      rw [Array.mem_toList_iff,getElem!_pos ts i live]
      exact Array.getElem_mem live
    rw [← Array.getLast?_toList,← Array.getLast?_toList,placed,spelling]
    constructor
    · intro t mem
      rcases List.mem_append.mp mem with kept | tail_
      · exact ⟨t,List.mem_of_mem_take kept,.refl⟩
      rcases List.mem_cons.mp tail_ with rfl | kept
      · exact ⟨_,member,rfl,rfl,Nat.le_refl _,.inr rfl⟩
      · exact ⟨t,List.mem_of_mem_drop kept,.refl⟩
    · have later : ¬ts.toList.length ≤ i := by simp [live]
      have ne := List.getLast?_isSome.mpr (List.ne_nil_of_mem member)
      rw [List.getLast?_append,List.getLast?_cons,List.getLast?_drop,if_neg later]
      cases e : ts.toList.getLast? <;> simp_all

end Terminal
end ViveProofs.Parser.Layout
