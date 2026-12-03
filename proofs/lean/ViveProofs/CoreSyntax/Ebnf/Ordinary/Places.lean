-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Ordinary.Rules
import ViveProofs.CoreSyntax.Ebnf.TypeWord
import ViveProofs.CoreSyntax.Ebnf.Ordinary.Packing

/-! The terminal components of a single physical slot word.
    An entry may mark its place vacant before a type annotation.
    Result names accept the annotation without a vacancy marker. -/
namespace ViveProofs.CoreSyntax.Ebnf.Ordinary
open Grammar.Rule (literal token ref)
open Header (Name)

def suffix (vacant : Bool) (ty : String) := (if vacant then "?" else "") ++ (":" ++ ty)

def Suffix (input : Bool) (w : String) := ∃ vacant ty, (vacant = true → input = true) ∧ TypeWord ty ∧ w = suffix vacant ty

def PlaceWord (input : Bool) (w : String) := Name w ∨ ∃ n tail, Name n ∧ Suffix input tail ∧ w = n ++ tail

theorem typed_iff : Packed g (token "TYPE") text ↔ TypeWord text := by
  constructor
  · rintro ⟨_,h,rfl⟩
    obtain ⟨_,rfl,valid⟩ := typeWord_token.mp h
    simpa using valid
  · intro ok; exact ⟨[text],typeWord_token.mpr ⟨text,rfl,ok⟩,(pack_one _).symm⟩

private theorem after : Packed g type_ w ↔ ∃ ty, TypeWord ty ∧ w = ":" ++ ty := by
  simp only [type_,Packed.seq_iff,Packed.lit_iff,typed_iff]
  exact ⟨fun ⟨_,t,h,x,ty⟩ => ⟨t,ty,x ▸ h⟩,fun ⟨t,ty,h⟩ => ⟨":",t,h,rfl,ty⟩⟩

theorem annotation_iff : Packed g (annotation input) w ↔ Suffix input w := by
  constructor
  · cases input
    · intro h
      obtain ⟨t,valid,rfl⟩ := after.mp h
      exact ⟨false,t,by simp,valid,by simp [suffix]⟩
    · change Packed g vacancy w → _
      rw [vacancy,Packed.seq_iff]
      rintro ⟨a,b,rfl,prep,ty⟩
      obtain ⟨t,valid,rfl⟩ := after.mp ty
      rw [Packed.optional_iff,Packed.lit_iff] at prep
      rcases prep with rfl | rfl
      · exact ⟨false,t,by simp,valid,rfl⟩
      · exact ⟨true,t,by simp,valid,rfl⟩
  · rintro ⟨v,t,allowed,ty,rfl⟩
    have ann : Packed g type_ (":" ++ t) := after.mpr ⟨_,ty,rfl⟩
    cases input <;> cases v
    · simpa [annotation,suffix] using ann
    · simp at allowed
    · exact Packed.absent.seq ann
    · exact (Packed.lit "?").present.seq ann

theorem place_iff : Packed g (place input) w ↔ PlaceWord input w := by
  simp only [place,Packed.seq_iff,name,Packed.identifier,Packed.optional_iff,annotation_iff]
  constructor
  · rintro ⟨n,tail,rfl,nm,h⟩
    rcases h with rfl | h
    · exact .inl (by simpa using nm)
    · exact .inr ⟨n,tail,nm,h,rfl⟩
  · rintro (h | ⟨n,tail,nm,y,rfl⟩)
    · exact ⟨w,"",by simp,h,.inl rfl⟩
    · exact ⟨_,_,rfl,nm,.inr y⟩

theorem PlaceWord.typed (n : Name key) (ty : TypeWord t) (allowed : vacant = true → input = true)
    (shape : w.toList = key.toList ++ Header.vacancy vacant ++ ':' :: t.toList) : PlaceWord input w := by
  refine .inr ⟨key,_,n,⟨vacant,t,allowed,ty,rfl⟩,?_⟩
  apply String.ext
  cases vacant <;> simpa [suffix,Header.vacancy,String.toList] using shape

end ViveProofs.CoreSyntax.Ebnf.Ordinary
