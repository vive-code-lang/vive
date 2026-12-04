-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Tables.Shapes
import ViveProofs.CoreSyntax.Physical.Tables.Offsets.Finish

/-! Optional privacy belongs to both tables, while the companion
    has its own name and width. -/
namespace ViveProofs.CoreSyntax.Ebnf.Tables
open Grammar.Rule (ref)
open Physical.Tables (spelling width_iff HeaderForm)
open Physical.Tables.Offsets (start visible clause Has)
open Header (Name)

def Extra (ws : List String) := ws = [] ∨ ∃ i w, ws = clause i w ∧ Name i

def Prelude (ws : List String) := ∃ hidden name wd suffix, ws = start hidden name wd ++ suffix ∧ Name name ∧ Extra suffix

private theorem widths_iff (r : Rules g) {ws} : Accepts g widths ws ↔ ∃ wd, ws = [spelling wd] := by
  rw [table_width_iff r.width]
  simp only [width_iff]
  exact ⟨fun ⟨_,w,e,n⟩ => ⟨w,n ▸ e⟩,fun ⟨w,e⟩ => ⟨_,w,e,rfl⟩⟩

private theorem option (r : Rules g) : Accepts g (.optional extra) ws ↔ Extra ws := by
  rw [optional,keyword]
  simp only [name_first,widths_iff r]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨_,rfl,i,_,rfl,n,w,rfl⟩
    exact ⟨i,w,rfl,n⟩
  · rintro ⟨i,w,rfl,name⟩
    exact ⟨_,rfl,i,_,rfl,name,w,rfl⟩

theorem Rules.header_iff (r : Rules g) : Accepts g (ref "table-header") ws ↔ Prelude ws := by
  rw [reference (r.forms "table-header" header (by simp [shapes])),sequence]
  simp only [keyword,name_first]
  simp only [sequence,widths_iff r,option r]
  simp only [optional,literal_iff]
  constructor
  · rintro ⟨_,_,rfl,qual,_,rfl,name,_,rfl,valid,_,suffix,rfl,⟨w,rfl⟩,extra_⟩
    rcases qual with rfl | rfl
    · exact ⟨false,name,w,suffix,rfl,valid,extra_⟩
    · exact ⟨true,name,w,suffix,rfl,valid,extra_⟩
  · rintro ⟨priv,name,w,opts,rfl,valid,rest⟩
    have prefix_ : visible priv = [] ∨ visible priv = ["private"] := by cases priv <;> simp [visible]
    refine ⟨visible priv,_,List.append_assoc ..,prefix_,_,rfl,name,_,rfl,valid,_,opts,rfl,⟨w,rfl⟩,rest⟩

theorem simple (h : HeaderForm hd n w) : Prelude hd := by
  rcases h with ⟨h|h,name⟩
  · exact ⟨false,n,w,[],h,name,.inl rfl⟩
  · exact ⟨true,n,w,[],h,name,.inl rfl⟩

theorem companion (h : Has d n wd idx iw) : Prelude d.header.words :=
  ⟨_,_,_,_,h.1,h.2.1,.inr ⟨_,_,rfl,h.2.2⟩⟩

end ViveProofs.CoreSyntax.Ebnf.Tables
