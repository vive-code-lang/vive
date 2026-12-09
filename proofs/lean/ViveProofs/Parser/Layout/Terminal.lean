-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical
import ViveProofs.Parser.Layout.Static.Sites

/-! A terminal expression or tuple is marked before ordinary statement expansion.
    Earlier rows and all expression operands retain their source sites. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
open Frame.Logical (Header)
namespace Terminal
open Frame.Logical.Terminal

def Selected (h : Header) (ts : Array Token) (i : Nat) :=
  h.hasFinalValue = true ∧ 1 < ts.size ∧
    rowStart ts (ts.size-1-1) = i ∧ ts[i]!.column = ts[0]!.column ∧ finalValue ts i (ts.size-1) (!h.anonymousOutput) = true

theorem start_iff : start? ts tuple = some i ↔ 1 < ts.size ∧
    rowStart ts (ts.size-1-1) = i ∧ ts[i]!.column = ts[0]!.column ∧ finalValue ts i (ts.size-1) tuple = true := by
  unfold start?
  by_cases live : 1 < ts.size
  · simp [guard,live,Alternative.failure]
    split <;> simp_all <;> grind
  · simp [guard,live,Alternative.failure]

private theorem earlier (ts : Array Token) (j : Nat) (d := 0) : Frame.Logical.Rows.start ts j d ≤ j := by
  rw [Frame.Logical.Rows.start]
  split
  · exact Nat.le_trans (earlier ts (j-1) _) (Nat.sub_le _ _)
  · exact Nat.le_refl _
termination_by j
decreasing_by simp_all; omega

theorem Selected.before (s : Selected h ts i) : i+1 < ts.size := by
  obtain ⟨_,live,rfl,_⟩ := s
  have bound : rowStart ts (ts.size-1-1) ≤ ts.size-1-1 := earlier ts _
  omega

/-- A rule has one outer-column condition before an unparenthesized
    delimiter and a nonempty value on its right. -/
def Chosen (ts : Array Token) (a : Frame.Logical.Terminal.Arm stop) :=
  rowStart ts (stop-1) = a.start ∧ ts[a.start]!.column = ts[0]!.column ∧
    delimiter? ts a.start stop = some a.arrow ∧ (a.start == a.arrow || value ts a.start a.arrow true) = true

theorem preceding_iff : preceding? ts stop = some a ↔ Chosen ts a := by
  cases a
  simp [preceding?,selection?,Chosen,guard,Option.bind_eq_some,Alternative.failure]
  grind

theorem entire {ts : Array Token} : Static.Traced ts.toList (ts.extract i j).toList := by
  intro t mem
  obtain ⟨k,h,rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp mem)
  rw [Array.getElem_extract]
  exact ⟨_,Array.mem_toList_iff.mpr (Array.getElem_mem _),.refl⟩

theorem synthetic {keyword : String} {ts : Array Token} (live : i < ts.size) :
    Static.Origin ts.toList (ts[i]!.toSite.token keyword) := by
  refine ⟨ts[i]!,?_,rfl,rfl,Nat.le_refl _,.inr rfl⟩
  rw [Array.mem_toList_iff,getElem!_pos ts i live]
  exact Array.getElem_mem live

def spelling (ts : Array Token) (i : Nat) :=
  ts[i]!.toSite.token (Frame.Logical.Terminal.marker ts[i]!) :: ts.toList.drop i

theorem inserted (live : i < ts.size) : (result (ts.extract i ts.size) (Frame.Logical.Terminal.marker ts[i]!)).toList = spelling ts i := by
  have found : 0 < (ts.extract i ts.size).size := by simp; omega
  have token : (ts.extract i ts.size)[0]! = ts[i]! := by
    rw [getElem!_pos (ts.extract i ts.size) 0 found, Array.getElem_extract, getElem!_pos ts i live]
    rfl
  unfold result spelling
  rw [token]
  simp [List.extract_eq_drop_take]
  apply List.take_of_length_le
  simp

abbrev applicable (h : Header) := h.hasFinalValue

inductive Indented (h : Header) (ts : Array Token) : Array Token → Prop
  | skipped (no : applicable h ≠ true) : Indented h ts ts
  | plain (no : finalRule? ts (!h.anonymousOutput) = none) (absent : ∀ i, ¬Selected h ts i) : Indented h ts ts
  | result (no : finalRule? ts (!h.anonymousOutput) = none) (at_ : Selected h ts i)
      (placed : written.toList = (ts.extract 0 i).toList ++ spelling ts i) : Indented h ts written

theorem indent_iff (h : Header) (ts : Array Token) : h.indented path ts = .ok written ↔ Indented h ts written := by
  constructor
  · unfold Header.indented
    split
    · rename_i yes
      unfold mark
      cases no : finalRule? ts (!h.anonymousOutput) <;> simp only [failAt,bind,Except.bind,pure,Except.pure]
      · cases hit : start? ts (!h.anonymousOutput)
        · intro eq; cases eq
          apply Indented.plain no
          intro i ⟨_,cond⟩
          have := start_iff.mpr cond
          simp [hit] at this
        · rename_i i
          intro got
          cases got
          have cond : Selected h ts i := ⟨yes,start_iff.mp hit⟩
          exact .result no cond (by rw [Array.toList_append, inserted (by have := cond.before; omega)])
      · simp
    · intro eq; cases eq
      exact .skipped (by assumption)
  · intro r
    cases r with
    | skipped no => simp [Header.indented,show h.hasFinalValue ≠ true from no]
    | plain no absent =>
      unfold Header.indented
      split
      · rename_i yes
        cases e : start? written (!h.anonymousOutput) with
        | none => simp [mark,no,e,pure,Except.pure,bind,Except.bind]
        | some i => exact (absent i ⟨yes,start_iff.mp e⟩).elim
      · rfl
    | result no cond placed =>
      simp [Header.indented,cond.1,mark,no,start_iff.mpr cond.2,bind,Except.bind,pure,Except.pure]
      apply Array.toList_inj.mp
      rw [Array.toList_append, inserted (by have := cond.before; omega),placed]

theorem Indented.sites (r : Indented h ts written) :
    Static.Traced ts.toList written.toList ∧ written.back? = ts.back? := by
  cases r with
  | skipped | plain => exact ⟨.refl,rfl⟩
  | @result i _ _ cond placed =>
    have live : i < ts.size := by have := cond.before; omega
    have member : ts[i]! ∈ ts.toList := by
      rw [Array.mem_toList_iff,getElem!_pos ts i live]
      exact Array.getElem_mem live
    rw [← Array.getLast?_toList,← Array.getLast?_toList,placed,spelling]
    constructor
    · apply Static.Traced.append entire
      exact Static.Traced.cons (synthetic live) (fun t mem => ⟨t,List.mem_of_mem_drop mem,.refl⟩)
    · have later : ¬ts.toList.length ≤ i := by simp [live]
      have ne := List.getLast?_isSome.mpr (List.ne_nil_of_mem member)
      rw [List.getLast?_append,List.getLast?_cons,List.getLast?_drop,if_neg later]
      cases e : ts.toList.getLast? <;> simp_all

end Terminal
end ViveProofs.Parser.Layout
