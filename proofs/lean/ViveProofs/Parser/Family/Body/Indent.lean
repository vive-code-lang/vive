-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Body.Extent

/-! The first content row fixes the removed prefix. Every other
    content row must support that removal. An indentation error
    identifies the earliest row with a shorter prefix. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame.FamilyBody (content padding)

namespace Body

def Leading (rows : Array String) (row : String) := ∃ i, ∃ h : i < rows.size, Until rows content 0 i ∧ row = rows[i]

theorem leading_iff : rows.find? content = some row ↔ Leading rows row := by
  rw [Array.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨ok,i,h,eq,all⟩
    refine ⟨i,h,⟨Nat.zero_le _,?_,by simp [eq,ok]⟩,eq.symm⟩
    intro j _ lt
    exact ⟨by omega,by simpa using all j lt⟩
  · rintro ⟨i,h,u,rfl⟩
    refine ⟨u.ending h,i,h,rfl,?_⟩
    intro j lt
    obtain ⟨_,miss⟩ := u.before j (Nat.zero_le _) lt
    simpa using miss

def Fits (rows : Array String) (depth : Nat) := ∀ row ∈ rows, content row → depth ≤ padding row

def short (depth : Nat) (row : String) := content row && padding row < depth

theorem fits_iff : rows.findIdx? (short d) = none ↔ Fits rows d := by
  simp [Array.findIdx?_eq_none_iff,short,Fits]

def Deficit (rows : Array String) (depth at_ : Nat) := at_ < rows.size ∧ Until rows (short depth) 0 at_

theorem deficit_iff : rows.findIdx? (short d) = some i ↔ Deficit rows d i := by
  rw [Array.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨live,bad,before_⟩
    exact ⟨live,Nat.zero_le _,fun j _ lt => ⟨Nat.lt_trans lt live,before_ j lt⟩,fun _ => bad⟩
  · rintro ⟨live,h⟩
    refine ⟨live,h.ending live,?_⟩
    intro j lt
    obtain ⟨_,ok⟩ := h.before j (Nat.zero_le _) lt
    exact ok

def Indent (rows : Array String) (depth : Nat) := (∃ row, Leading rows row ∧ depth = padding row) ∧ Fits rows depth

theorem Indent.nonempty (h : Indent rows d) : 0 < rows.size := by
  obtain ⟨⟨_,⟨_,live,_⟩,_⟩,_⟩ := h
  omega

theorem Indent.unique (h : Indent rows d) (g : Indent rows k) : d = k := by
  obtain ⟨⟨_,⟨a,_,u,rfl⟩,rfl⟩,_⟩ := h
  obtain ⟨⟨_,⟨b,_,v,rfl⟩,rfl⟩,_⟩ := g
  have := u.unique v
  subst b
  rfl

end Body

end ViveProofs.Parser.Family
