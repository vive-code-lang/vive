-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Tables.Shapes
import ViveProofs.CoreSyntax.Physical.Tables.Offsets.Finish

/-! Optional privacy belongs to both tables, while the companion
    has its own name and width. -/
namespace ViveProofs.CoreSyntax.Ebnf.Tables
open Grammar.Rule (ref)
open Physical.Tables (spelling Spells width_iff HeaderForm)
open Physical.Tables.Offsets (visible Has)
open Header (Name)

def Extra (ws : List String) := ws = [] ∨ ∃ i s w, ws = ["offsets",i,s] ∧ Name i ∧ Spells s w

def Prelude (ws : List String) := ∃ hidden name s w suffix,
  ws = visible hidden ++ ["table",name,s] ++ suffix ∧ Name name ∧ Spells s w ∧ Extra suffix

private theorem widths_iff (r : Rules g) {ws} : Accepts g widths ws ↔ ∃ s w, ws = [s] ∧ Spells s w := by
  rw [table_width_iff r.width]
  simp only [width_iff]

private theorem option (r : Rules g) : Accepts g (.optional extra) ws ↔ Extra ws := by
  rw [optional,keyword]
  simp only [name_first,widths_iff r]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨_,rfl,i,_,rfl,n,s,w,rfl,label⟩
    exact ⟨i,s,w,rfl,n,label⟩
  · rintro ⟨i,s,w,rfl,name,label⟩
    exact ⟨_,rfl,i,_,rfl,name,s,w,rfl,label⟩

theorem Rules.header_iff (r : Rules g) : Accepts g (ref "table-header") ws ↔ Prelude ws := by
  rw [reference (r.forms "table-header" header (by simp [shapes])),sequence]
  simp only [keyword,name_first]
  simp only [sequence,widths_iff r,option r]
  simp only [optional,literal_iff]
  constructor
  · rintro ⟨_,_,rfl,qual,_,rfl,name,_,rfl,valid,_,suffix,rfl,⟨s,w,rfl,label⟩,extra_⟩
    rcases qual with rfl | rfl
    · exact ⟨false,name,s,w,suffix,rfl,valid,label,extra_⟩
    · exact ⟨true,name,s,w,suffix,rfl,valid,label,extra_⟩
  · rintro ⟨priv,name,s,w,opts,rfl,valid,label,rest⟩
    have prefix_ : visible priv = [] ∨ visible priv = ["private"] := by cases priv <;> simp [visible]
    refine ⟨visible priv,_,List.append_assoc ..,prefix_,_,rfl,name,_,rfl,valid,_,opts,rfl,⟨s,w,rfl,label⟩,rest⟩

theorem simple (h : HeaderForm hd n w) : Prelude hd := by
  rcases h with ⟨s,h|h,label,name⟩
  · exact ⟨false,n,s,w,[],h,name,label,.inl rfl⟩
  · exact ⟨true,n,s,w,[],h,name,label,.inl rfl⟩

theorem companion (h : Has d n wd idx iw) : Prelude d.header.words :=
  ⟨_,n,spelling wd,wd,_,h.1,h.2.1,.inl rfl,.inr ⟨idx,spelling iw,iw,rfl,h.2.2,.inl rfl⟩⟩

end ViveProofs.CoreSyntax.Ebnf.Tables
