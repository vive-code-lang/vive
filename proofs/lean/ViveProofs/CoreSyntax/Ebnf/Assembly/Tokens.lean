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
open Vive.Core.Assembly (Feature)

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
  have item (w : String) : vocabulary.token "ASM-CLOBBER" w ↔
      Name (Vive.Core.Assembly.registerBase w) ∨ (Vive.Core.Assembly.registerRange? w).isSome := by
    change Vive.Core.Assembly.validClobber w ↔ _
    simp [Vive.Core.Assembly.validClobber,Grammar.Lexical.name_iff]
  exact ⟨fun h w m => (item w).mp (atom_list h w m),
    fun h => list_atoms (fun w m => (item w).mpr (h w m))⟩

private theorem names_iff : Accepts g names ws ↔ ∀ w ∈ ws, Name w := by
  exact ⟨fun h w m => (Grammar.Lexical.name_iff w false).mp (atom_list h w m),
    fun h => list_atoms (fun w m => (Grammar.Lexical.name_iff w false).mpr (h w m))⟩

theorem inputs_iff : Accepts g inputs ws ↔ ∃ n ns, ws = n::ns ∧ Physical.Assembly.InputNames (n::ns) := by
  rw [sequence]
  constructor
  · rintro ⟨_,_,rfl,head,more⟩
    cases head with
    | token ok =>
      refine ⟨_,_,rfl,?_⟩
      simpa [Physical.Assembly.InputNames] using And.intro ((Grammar.Lexical.name_iff ..).mp ok) (names_iff.mp more)
  · rintro ⟨n,ns,rfl,valid⟩
    exact ⟨[n],ns,rfl,.token ((Grammar.Lexical.name_iff ..).mpr (valid n (.head _))),
      names_iff.mpr fun x m => valid x (.tail _ m)⟩

theorem macro_features : Accepts g names ws ↔ ∃ fs, Each (Requirement (.targetMacro n)) ws fs := by
  rw [names_iff,each_exists]
  exact ⟨fun h w m => ⟨_,bare (h w m)⟩,fun h w m => let ⟨_,f⟩ := h w m; plain f⟩

private theorem features (read : ∀ w, vocabulary.token k w = (Feature.parse arch w).isSome) :
    Accepts g (many (token k)) ws ↔ ∃ fs, Each (Requirement arch) ws fs := by
  rw [each_exists]
  have hit w : vocabulary.token k w ↔ ∃ f, Requirement arch w f := by
    simp only [read,Option.isSome_iff_exists,Physical.Assembly.requirement_iff]
  exact ⟨fun h w m => (hit w).mp (atom_list h w m),fun h => list_atoms (fun w m => (hit w).mpr (h w m))⟩

theorem x86_features : Accepts g (many (token "X86-FEATURE")) ws ↔ ∃ fs, Each (Requirement .x86_64) ws fs :=
  features fun _ => rfl

theorem arm_features : Accepts g (many (token "ARM-FEATURE")) ws ↔ ∃ fs, Each (Requirement .aarch64) ws fs :=
  features fun _ => rfl

theorem macro_iff : Accepts g (token "TARGET-MACRO") ws ↔ ∃ n, ws = [n] ∧ Architecture n (.targetMacro n) := by
  constructor
  · intro sym
    cases sym with
    | token ok =>
      obtain ⟨pre,id⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨cs,start⟩ := (Text.startsWith_iff ..).mp pre
      exact ⟨_,rfl,.toolchain start ((Grammar.Lexical.name_iff ..).mp id)⟩
  · rintro ⟨word,rfl,h⟩
    cases h with
    | toolchain pref valid =>
      exact .token (Bool.and_eq_true_iff.mpr
        ⟨(Text.startsWith_iff ..).mpr ⟨_,pref⟩,(Grammar.Lexical.name_iff ..).mpr valid⟩)

theorem text_iff : Accepts g (token "ASM-TEXT") ws ↔ ∃ text, ws = [text] := by
  constructor
  · intro h; cases h; exact ⟨_,rfl⟩
  · rintro ⟨_,rfl⟩; exact .token rfl

end ViveProofs.CoreSyntax.Ebnf.Assembly
