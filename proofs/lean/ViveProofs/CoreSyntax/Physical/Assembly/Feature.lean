-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Assembly.Target

/-! Every target accepts compiler macros. AArch64 can name a hardware
    capability and extension. Four x86 components select the CPUID syntax. -/
namespace ViveProofs.CoreSyntax.Physical.Assembly
open Vive.Core.Assembly (Arch Feature Register)
open Grammar.Lexical (Name name_iff)
open Text (Delimited Natural)

def Prefixed (s key : String) := ∃ rest, s.toList = key.toList ++ rest ∧ rest ≠ []

private theorem prefixed_iff (s key : String) :
    s.startsWith key ∧ s ≠ key ↔ Prefixed s key := by
  rw [Text.startsWith_iff]
  constructor
  · rintro ⟨⟨xs,h⟩,ne⟩
    exact ⟨xs,h,fun e => ne (String.ext (by simpa [e] using h))⟩
  · rintro ⟨xs,h,ne⟩
    refine ⟨⟨xs,h⟩,fun e => ne ?_⟩
    simpa [e] using h.symm

inductive Requirement : Arch → String → Feature → Prop
  | compiler (parts : Delimited '.' text.toList [n]) (valid : Name n) :
      Requirement arch text (.compiler n none)
  | hwcap (parts : Delimited '.' text.toList [n,flag,ext])
      (macroName : Name n) (valid : Name flag) (extension : Name ext)
      (cap : Prefixed flag "HWCAP_" ∨ Prefixed flag "HWCAP2_") :
      Requirement .aarch64 text (.hwcap n flag ext)
  | cpuid {text n leaf : String} {reg : Register} {bit : String} {k i : Nat} (parts : Delimited '.' text.toList [n,leaf,reg.name,bit]) (valid : Name n)
      (page : Natural leaf k) (fits : k < 2^32) (index : Natural bit i) (small : i < 32) :
      Requirement .x86_64 text (.compiler n (some ⟨k.toUInt32,reg,⟨i,small⟩⟩))
  | query (parts : Delimited '.' text.toList ("cpu"::n::tail)) (count : ∀ x y, tail ≠ [x,y])
      (valid : Name n true) (components : ∀ word ∈ tail, Component word) :
      Requirement .x86_64 text (.cpu (String.intercalate "." (n::tail)))

theorem Requirement.read (h : Requirement arch text f) : Feature.parse arch text = some f := by
  cases h with
  | compiler parts valid =>
    simp [Feature.parse,separated.mpr parts,(name_iff ..).mpr valid,guard]
  | hwcap parts macroName valid extension cap =>
    simp [Feature.parse,separated.mpr parts,(name_iff ..).mpr macroName,(name_iff ..).mpr valid,
      (name_iff ..).mpr extension,guard,prefixed_iff,cap]
  | @cpuid _ n leaf reg bit k i parts valid page fits index small =>
    have named := (register_iff (r := reg)).mpr rfl
    unfold lookup at named
    simp [Feature.parse,separated.mpr parts,(name_iff ..).mpr valid,named,
      (Text.toNat_iff _).mpr page,(Text.toNat_iff _).mpr index,fits,small,guard]
  | query parts count valid all =>
    have ready := (components_iff.mpr all)
    simp [Feature.parse,separated.mpr parts,(name_iff _ true).mpr valid,cpu_name parts,guard,ready,count]

theorem requirement (h : Feature.parse arch text = some f) : Requirement arch text f := by
  unfold Feature.parse at h
  split at h
  · rename_i n part
    simp [guard,Option.bind_eq_some] at h
    obtain ⟨name,rfl⟩ := h
    exact .compiler (separated.mp part) ((name_iff ..).mp name)
  · rename_i n flag ext parts
    simp [guard,Option.bind_eq_some,prefixed_iff] at h
    obtain ⟨⟨name,valid,extension⟩,cap,rfl⟩ := h
    exact .hwcap (separated.mp parts) ((name_iff ..).mp name) ((name_iff ..).mp valid)
      ((name_iff ..).mp extension) (Classical.or_iff_not_imp_left.mpr cap)
  · rename_i n leaf reg bit parts
    simp [guard,Option.bind_eq_some] at h
    obtain ⟨valid,h⟩ := h
    split at h
    · rename_i r found
      have regName : reg = r.name := register_iff.mp found
      subst reg
      simp [Option.bind_eq_some] at h
      obtain ⟨_,num,fits,_,pos,small,rfl⟩ := h
      exact .cpuid (separated.mp parts) ((name_iff _).mp valid) ((Text.toNat_iff _).mp num)
        fits ((Text.toNat_iff _).mp pos) small
    · cases h
  · rename_i n suffix exc pair
    simp [guard,Option.bind_eq_some,components_iff] at h
    obtain ⟨valid,all,rfl⟩ := h
    rw [cpu_name (separated.mp pair)]
    exact .query (separated.mp pair) exc ((name_iff _ true).mp valid) ((components_iff (ws := suffix)).mp (by simpa using all))
  · cases h

theorem requirement_iff : Feature.parse arch text = some f ↔ Requirement arch text f := ⟨requirement,Requirement.read⟩

end ViveProofs.CoreSyntax.Physical.Assembly
