-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Syntax.Assembly
import ViveProofs.Grammar.Identifier
import ViveProofs.Text.Natural
import ViveProofs.Text.Prefix
import ViveProofs.Text.Join

/-! Architecture and register names in private assembly declarations.
    Target macros have an explicit double-underscore prefix. -/
namespace ViveProofs.CoreSyntax.Physical.Assembly
open Vive.Core.Assembly (Arch Register)
open Vive.Core.Syntax.Assembly (architecture)
open Grammar.Lexical (Name name_iff)
open Text (Delimited)

inductive Architecture : String → Arch → Prop
  | arm : Architecture "aarch64" .aarch64
  | x86 : Architecture "x86_64" .x86_64
  | toolchain (pref : name.toList = '_' :: '_' :: cs) (valid : Name name) : Architecture name (.targetMacro name)

theorem architecture_iff : architecture name = some arch ↔ Architecture name arch := by
  constructor
  · intro h
    unfold architecture at h
    split at h
    · cases h; exact .arm
    · cases h; exact .x86
    · split at h
      · rename_i ok
        cases h
        obtain ⟨pre,id⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨cs,start⟩ := (Text.startsWith_iff ..).mp pre
        exact .toolchain start ((name_iff ..).mp id)
      · cases h
  · intro h
    cases h with
    | arm | x86 => rfl
    | toolchain starts valid =>
      have pre := (Text.startsWith_iff name "__").mpr ⟨_,starts⟩
      unfold architecture
      split
      · exact ((show 'a' ≠ '_' by decide) (List.cons.inj starts).1).elim
      · exact ((show 'x' ≠ '_' by decide) (List.cons.inj starts).1).elim
      · simp [pre,(name_iff ..).mpr valid]

def lookup (word : String) := [Register.eax,.ebx,.ecx,.edx].find? (·.name == word)

theorem register_iff : lookup s = some r ↔ s = r.name := by
  constructor
  · intro eq
    exact (eq_of_beq (List.find?_eq_some_iff_append.mp eq).1).symm
  · rintro rfl; cases r <;> rfl

def Component (s : String) := s.toList ≠ [] ∧ ∀ c ∈ s.toList, c.isAlphanum = true

private theorem component_iff {s : String} :
    (!s.isEmpty && s.toSubstring.all Char.isAlphanum) = true ↔ Component s := by
  have suff := Text.Suffix.all (i := 0) (Text.Suffix.start s) Char.isAlphanum
  simp only [Bool.and_eq_true,Bool.not_eq_true',Text.filled,Substring.all,Substring.any,String.toSubstring,Component]
  exact and_congr Iff.rfl suff

theorem components_iff {ws : List String} :
    (ws.all fun part => !part.isEmpty && part.toSubstring.all Char.isAlphanum) = true ↔ ∀ w ∈ ws, Component w := by
  simp only [List.all_eq_true,component_iff]

theorem separated {text : String} : text.splitOn "." = parts ↔ Delimited '.' text.toList parts :=
  Text.splitOn_iff text '.'

theorem cpu_name {text : String} (h : Delimited '.' text.toList ("cpu"::n::more)) :
    text.drop 4 = String.intercalate "." (n::more) := by
  have join : String.intercalate "." ("cpu"::n::more) = text := h.join
  rw [←join,Text.intercalate_cons _ _ _ (by simp)]
  apply String.ext
  rw [Text.drop_eq]
  rfl

end ViveProofs.CoreSyntax.Physical.Assembly
