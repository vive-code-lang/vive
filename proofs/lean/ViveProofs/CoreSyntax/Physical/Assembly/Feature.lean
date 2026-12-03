-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Assembly.Target

/-! A feature is a compile-time macro, a macro with a CPUID test, or a
    compiler CPU query. Four components select the CPUID syntax. -/
namespace ViveProofs.CoreSyntax.Physical.Assembly
open Vive.Core.Assembly (Arch Feature Register)
open Grammar.Lexical (Name name_iff)
open Text (Delimited Natural)

inductive Requirement : Arch → String → Feature → Prop
  | compiler (parts : Delimited '.' text.toList [n]) (valid : Name n) :
      Requirement arch text (.compiler n none)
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
  · rename_i n leaf reg bit parts
    cases arch <;> simp [guard,Option.bind_eq_some] at h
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
    cases arch <;> simp [guard,Option.bind_eq_some,components_iff] at h
    obtain ⟨valid,all,rfl⟩ := h
    rw [cpu_name (separated.mp pair)]
    exact .query (separated.mp pair) exc ((name_iff _ true).mp valid) ((components_iff (ws := suffix)).mp (by simpa using all))
  · cases h

theorem requirement_iff : Feature.parse arch text = some f ↔ Requirement arch text f := ⟨requirement,Requirement.read⟩

end ViveProofs.CoreSyntax.Physical.Assembly
