-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Assembly.Tokens

/-! Target and member productions are exact descriptions of the
    physical rows consumed by the assembly reader. -/
namespace ViveProofs.CoreSyntax.Ebnf.Assembly
open Grammar.Rule (ref)
open Physical.Assembly (Target Registers Step Mode InputNames)
open Vive.Core.Assembly (Variant)

theorem Rules.target_iff (r : Rules g) : Accepts g (ref "assembly-target") ws ↔
    ∃ name features v, ws = name::features ∧ Target name features v := by
  rw [reference (r.forms "assembly-target" target (by simp [shapes])),choice,choice,keyword,keyword,sequence]
  constructor
  · rintro (⟨_,rfl,read⟩ | ⟨_,rfl,read⟩ | ⟨_,_,rfl,read,features⟩)
    · obtain ⟨_,fs⟩ := x86_features.mp read
      exact ⟨_,_,_,rfl,_,_,.x86,fs,rfl⟩
    · obtain ⟨_,fs⟩ := arm_features.mp read
      exact ⟨_,_,_,rfl,_,_,.arm,fs,rfl⟩
    · obtain ⟨n,rfl,a⟩ := macro_iff.mp read
      obtain ⟨_,fs⟩ := (macro_features (n:=n)).mp features
      exact ⟨_,_,_,rfl,_,_,a,fs,rfl⟩
  · rintro ⟨n,ws,_,rfl,arch,fs,a,h,rfl⟩
    cases a with
    | x86 => exact .inl ⟨_,rfl,x86_features.mpr ⟨fs,h⟩⟩
    | arm => exact .inr (.inl ⟨_,rfl,arm_features.mpr ⟨fs,h⟩⟩)
    | toolchain pre valid =>
      exact .inr (.inr ⟨[_],_,rfl,macro_iff.mpr ⟨_,rfl,.toolchain pre valid⟩,macro_features.mpr ⟨fs,h⟩⟩)

private theorem input_mode_iff : Accepts g inputMode ws ↔ ∃ kind m, ws = [kind] ∧ Mode kind m := by
  simp only [inputMode,choice,literal_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨_,.rm,rfl,rfl⟩
    · exact ⟨_,.scratch,rfl,rfl⟩
  · rintro ⟨kind,m,rfl,h⟩
    cases m <;> simp_all [Mode]

private theorem operand_iff : Accepts g operand ws ↔
    ∃ kind m n ns, ws = "operand"::kind::n::ns ∧ Mode kind m ∧ InputNames (n::ns) := by
  rw [operand,keyword]
  simp only [sequence (a:=inputMode) (b:=inputs),input_mode_iff,inputs_iff]
  constructor
  · rintro ⟨_,rfl,_,_,rfl,⟨kind,m,rfl,role⟩,n,ns,rfl,valid⟩
    exact ⟨kind,m,n,ns,rfl,role,valid⟩
  · rintro ⟨kind,m,n,ns,rfl,role,valid⟩
    exact ⟨_,rfl,[kind],n::ns,rfl,⟨kind,m,rfl,role⟩,n,ns,rfl,valid⟩

theorem Rules.member_iff (r : Rules g) : Accepts g (ref "assembly-member") ws ↔
    (∃ regs, ws = "clobber"::regs ∧ Registers regs) ∨
    (∃ kind m n ns, ws = "operand"::kind::n::ns ∧ Mode kind m ∧ InputNames (n::ns)) ∨ ∃ s, ws = ["|",s] := by
  rw [reference (r.forms "assembly-member" member (by simp [shapes])),choice,choice,operand_iff,keyword,keyword]
  simp only [registers,text_iff]
  exact or_congr Iff.rfl (or_congr Iff.rfl ⟨fun ⟨_,e,s,f⟩ => ⟨s,f ▸ e⟩,fun ⟨s,e⟩ => ⟨[s],e,s,rfl⟩⟩)

theorem Rules.add_iff (r : Rules g) (v : Variant) (before : List Variant) :
    Accepts g (ref "assembly-member") ws ↔ ∃ u, Step ws (v::before) (u::before) := by
  rw [r.member_iff]
  constructor
  · rintro (⟨rs,rfl,ready⟩ | ⟨kind,m,n,ns,rfl,role,ready⟩ | ⟨_,rfl⟩)
    · exact ⟨_,.clobber ready⟩
    · exact ⟨_,.inputs role ready⟩
    · exact ⟨_,.instruction⟩
  · rintro ⟨u,s⟩
    generalize eq : (u::before) = vs at s
    cases s with
    | target _ =>
      have len := congrArg List.length eq
      simp at len
    | clobber ready => exact .inl ⟨_,rfl,ready⟩
    | inputs role ready => exact .inr (.inl ⟨_,_,_,_,rfl,role,ready⟩)
    | instruction => exact .inr (.inr ⟨_,rfl⟩)

end ViveProofs.CoreSyntax.Ebnf.Assembly
