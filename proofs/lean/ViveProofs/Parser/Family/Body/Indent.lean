-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Body.Extent

/-! The first content row fixes the removed prefix. Every logical
    row must support that removal. An indentation error
    identifies the earliest row with a shorter prefix. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame.FamilyBody (content padding firstStart?)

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

def Fits (rows : Array String) (width : Nat) :=
  ∀ i (live : i < rows.size), depth rows 0 i = 0 → content rows[i] → width ≤ padding rows[i]

def short (width : Nat) (row : String) := content row && padding row < width

theorem fits_iff : firstStart? rows (short d) = none ↔ Fits rows d := by
  simp [first_none,At,short,Fits]

def Deficit (rows : Array String) (width at_ : Nat) :=
  at_ < rows.size ∧ UntilStart rows (short width) 0 at_

theorem deficit_iff : firstStart? rows (short d) = some i ↔ Deficit rows d i := first_hit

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
