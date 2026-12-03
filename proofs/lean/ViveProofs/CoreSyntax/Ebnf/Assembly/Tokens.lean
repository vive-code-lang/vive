-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Words
import ViveProofs.CoreSyntax.Ebnf.Assembly.Shapes
import ViveProofs.CoreSyntax.Ebnf.Assembly.Features

/-! The list-valued grammar clauses preserve one feature or register
    per original word, in written order. -/
namespace ViveProofs.CoreSyntax.Ebnf.Assembly
open Grammar.Rule (token many)
open Physical.Assembly (Architecture Requirement Registers)
open Grammar.Lexical (Name)
open Types (Each)
open Vive.Core.Assembly (Arch)

private theorem atom_list (h : Accepts g (many (token k)) ws) : ∀ w ∈ ws, vocabulary.token k w := by
  generalize eq : many (token k) = shape at h
  induction h <;> cases eq
  case nil => simp
  case more hd _ _ ih =>
    cases hd with
    | token ok => simpa using And.intro ok (ih rfl)

private theorem list_atoms (h : ∀ w ∈ ws, vocabulary.token k w) : Accepts g (many (token k)) ws := by
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    exact .more (.token (h w (.head _))) (ih (fun x m => h x (.tail _ m)))

private theorem each_exists {r : α → β → Prop} {xs : List α} :
    (∃ ys, Each r xs ys) ↔ ∀ x ∈ xs, ∃ y, r x y := by
  constructor
  · rintro ⟨ys,p⟩ x m
    obtain ⟨y,_,e⟩ := p.left m
    exact ⟨y,e⟩
  · intro ready
    induction xs with
    | nil => exact ⟨[],.nil⟩
    | cons x xs ih =>
      obtain ⟨y,hit⟩ := ready x (.head _)
      obtain ⟨ys,tail⟩ := ih (fun x m => ready x (.tail _ m))
      exact ⟨_,.cons hit tail⟩

theorem registers : Accepts g regs ws ↔ Registers ws := by
  exact ⟨fun h w m => (Grammar.Lexical.name_iff w false).mp (atom_list h w m),
    fun h => list_atoms (fun w m => (Grammar.Lexical.name_iff w false).mpr (h w m))⟩

theorem native_features (other : arch ≠ .x86_64) : Accepts g regs ws ↔ ∃ fs, Each (Requirement arch) ws fs := by
  rw [registers,each_exists]
  exact ⟨fun h w m => ⟨_,bare (h w m)⟩,fun h w m => let ⟨_,f⟩ := h w m; plain other f⟩

theorem x86_features : Accepts g (many (token "X86-FEATURE")) ws ↔ ∃ fs, Each (Requirement .x86_64) ws fs := by
  rw [each_exists]
  constructor
  · intro h w m
    obtain ⟨f,ok⟩ := Option.isSome_iff_exists.mp (atom_list h w m)
    exact ⟨f,Physical.Assembly.requirement ok⟩
  · intro h
    apply list_atoms
    intro w m
    obtain ⟨f,ok⟩ := h w m
    exact Option.isSome_iff_exists.mpr ⟨f,ok.read⟩

theorem native_iff : Accepts g native ws ↔ ∃ n a, ws = [n] ∧ Architecture n a ∧ a ≠ .x86_64 := by
  rw [choice]
  constructor
  · rintro (arm | sym)
    · exact ⟨_,_,literal_iff.mp arm,.arm,by simp⟩
    · cases sym with
      | token ok =>
        obtain ⟨pre,id⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨cs,start⟩ := (Text.startsWith_iff ..).mp pre
        exact ⟨_,_,rfl,.toolchain start ((Grammar.Lexical.name_iff ..).mp id),by simp⟩
  · rintro ⟨word,a,rfl,h,other⟩
    cases h with
    | x86 => contradiction
    | arm => exact .inl (literal_iff.mpr rfl)
    | toolchain pref valid =>
      exact .inr (.token (Bool.and_eq_true_iff.mpr
        ⟨(Text.startsWith_iff ..).mpr ⟨_,pref⟩,(Grammar.Lexical.name_iff ..).mpr valid⟩))

theorem text_iff : Accepts g (token "ASM-TEXT") ws ↔ ∃ text, ws = [text] := by
  constructor
  · intro h; cases h; exact ⟨_,rfl⟩
  · rintro ⟨_,rfl⟩; exact .token rfl

end ViveProofs.CoreSyntax.Ebnf.Assembly
