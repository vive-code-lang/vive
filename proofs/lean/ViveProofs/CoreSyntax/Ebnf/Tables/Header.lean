-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.HeaderKinds
import ViveProofs.CoreSyntax.Ebnf.Tables.Shapes
import ViveProofs.CoreSyntax.Physical.Tables.Offsets.Finish

/-! Explicit publication belongs to both tables, while the companion
    has its own name and width. -/
namespace ViveProofs.CoreSyntax.Ebnf.Tables
open Grammar.Rule (ref)
open Physical.Tables (spelling Spells width_iff HeaderForm)
open Physical.Tables.Offsets (Has)
open Header (Symbol)

def Extra (ws : List String) := ws = [] ∨ ∃ i s w, ws = ["offsets",i,s] ∧ Symbol i ∧ Spells s w

def marker (pub : Bool) := if pub then ["pub"] else []

def Prelude (ws : List String) := ∃ pub name s w suffix,
  ws = marker pub ++ ["table",name,s] ++ suffix ∧ Symbol name ∧ Spells s w ∧ Extra suffix

private theorem widths_iff (r : Rules g) {ws} : Accepts g widths ws ↔ ∃ s w, ws = [s] ∧ Spells s w := by
  rw [table_width_iff r.width]
  simp only [width_iff]

private theorem option (r : Rules g) : Accepts g (.optional extra) ws ↔ Extra ws := by
  rw [optional,keyword]
  simp only [symbol_first,widths_iff r]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨_,rfl,i,_,rfl,n,s,w,rfl,label⟩
    exact ⟨i,s,w,rfl,n,label⟩
  · rintro ⟨i,s,w,rfl,name,label⟩
    exact ⟨_,rfl,i,_,rfl,name,s,w,rfl,label⟩

theorem Rules.header_iff (r : Rules g) : Accepts g (ref "table-header") ws ↔ Prelude ws := by
  rw [reference (r.forms "table-header" header (by simp [shapes])),sequence]
  simp only [keyword,symbol_first]
  simp only [sequence,widths_iff r,option r]
  simp only [optional,literal_iff]
  constructor
  · rintro ⟨_,_,rfl,qual,_,rfl,name,_,rfl,valid,_,suffix,rfl,⟨s,w,rfl,label⟩,extra_⟩
    rcases qual with rfl | rfl
    · exact ⟨false,name,s,w,suffix,rfl,valid,label,extra_⟩
    · exact ⟨true,name,s,w,suffix,rfl,valid,label,extra_⟩
  · rintro ⟨pub,name,s,w,opts,rfl,valid,label,rest⟩
    have prefix_ : marker pub = [] ∨ marker pub = ["pub"] := by cases pub <;> simp [marker]
    refine ⟨marker pub,_,List.append_assoc ..,prefix_,_,rfl,name,_,rfl,valid,_,opts,rfl,⟨s,w,rfl,label⟩,rest⟩

theorem simple (h : HeaderForm hd n w) : Prelude (Vive.Source.sourceHeader hd) := by
  simp only [HeaderForm,Physical.Tables.WorkerName,Bool.false_eq_true,false_and,or_false] at h
  rcases h with ⟨s,rfl|rfl,label,name⟩
  · exact ⟨true,n,s,w,[],rfl,name,label,.inl rfl⟩
  · exact ⟨false,n,s,w,[],rfl,name,label,.inl rfl⟩

theorem companion (h : Has d n wd idx iw) : Prelude (Vive.Source.sourceHeader d.header.words) := by
  refine ⟨!d.isPrivate,n,spelling wd,wd,_,?_,h.2.1,.inl rfl,.inr ⟨idx,spelling iw,iw,rfl,h.2.2,.inl rfl⟩⟩
  rw [h.1]
  cases d.isPrivate <;> rfl

end ViveProofs.CoreSyntax.Ebnf.Tables
