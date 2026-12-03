-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.FrameField

/-! A packed percent reference has the spelling and identifier
    classes of the maintained frame-ref production. -/
namespace ViveProofs.CoreSyntax.Ebnf.FrameRules
open Grammar.Rule (ref)
open Header (Name)

def RefWords (w : String) :=
  ∃ n state, Schemas.Ref w n state ∧ Name n ∧ ∀ x, state = some x → Name x

theorem reference_words (r : FrameRules g) : Accepts g (ref "frame-ref") ws ↔
    ∃ n, Name n ∧ (ws = ["%",n] ∨ ∃ s, Name s ∧ ws = ["%",n,".",s]) := by
  simp only [reference r.group,frameRef,keyword,name_first,optional,name_iff]
  constructor
  · rintro ⟨_,rfl,n,_,rfl,ok,rfl | ⟨_,rfl,s,rfl,valid⟩⟩
    · exact ⟨n,ok,.inl rfl⟩
    · exact ⟨n,ok,.inr ⟨s,valid,rfl⟩⟩
  · rintro ⟨n,ok,rfl | ⟨s,valid,rfl⟩⟩
    · exact ⟨_,rfl,n,_,rfl,ok,.inl rfl⟩
    · exact ⟨_,rfl,n,_,rfl,ok,.inr ⟨_,rfl,s,rfl,valid⟩⟩

private theorem plain : Schemas.Ref (pack ["%",n]) n none := by simp [Schemas.Ref,pack,Schemas.suffix]
private theorem named : Schemas.Ref (pack ["%",n,".",s]) n (some s) := by simp [Schemas.Ref,pack,Schemas.suffix]

theorem reference_iff (r : FrameRules g) : Packed g (ref "frame-ref") w ↔ RefWords w := by
  simp only [Packed,reference_words r]
  constructor
  · rintro ⟨_,⟨n,ok,rfl | ⟨s,valid,rfl⟩⟩,rfl⟩
    · exact ⟨n,none,plain,ok,by simp⟩
    · exact ⟨n,some s,named,ok,by simp [valid]⟩
  · rintro ⟨n,which,h,ok,valid⟩
    cases which with
    | none => exact ⟨_,⟨n,ok,.inl rfl⟩,String.ext (h.trans plain.symm)⟩
    | some s => exact ⟨_,⟨n,ok,.inr ⟨s,valid s rfl,rfl⟩⟩,String.ext (h.trans named.symm)⟩

theorem resolved (r : FrameRules g) (schemas : Schemas.Collection ms fs) (match_ : Schemas.Chosen fs w u) :
    Packed g (ref "frame-ref") w := by
  obtain ⟨state,form,mem,se⟩ := match_
  have ok := (schemas.ready mem).toProper
  exact (reference_iff r).mpr ⟨_,_,form,ok.name,se.key ok⟩

end ViveProofs.CoreSyntax.Ebnf.FrameRules

