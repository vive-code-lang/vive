-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.ByteLayout
import ViveProofs.CoreSyntax.Import.Targets
import ViveProofs.CoreSyntax.Import.Discover

/-! C0 imports, including the four cases admitted by the ordinary
    import-line grammar and the lexical rules for the target word. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rule Rules)
open Grammar.Rule (ref token literal)
open Vive.Std (Library)
local infixr:60 " ⋅ " => Rule.seq

theorem path_iff : Accepts g (token "PATH") ws ↔ ∃ w, ws = [w] ∧ Import.Path w := by
  rw [token_iff]
  simp only [vocabulary,Import.path_iff]

theorem module_iff : Accepts g (token "MODULE") ws ↔ ∃ w, ws = [w] ∧ Import.Dotted w := by
  rw [token_iff]
  simp only [vocabulary,Import.dotted_iff]

namespace Imports

def library := Rule.alt (literal "channel") (.alt (literal "publication") (literal "transaction"))
def qualifier := literal "as" ⋅ token "NAME"
def filename := token "PATH" ⋅ Rule.optional qualifier
def parameter := literal "proc" ⋅ token "NAME"
def qualified := token "MODULE" ⋅ literal "as" ⋅ token "NAME"
def target := Rule.alt (ref "library") (.alt filename (.alt parameter qualified))
def command := literal "import" ⋅ target ⋅ token "NL"

def Ruleset (g : Rules) := g.lookup "library" = some library ∧ g.lookup "import-line" = some command

instance : Decidable (Ruleset g) := by unfold Ruleset; infer_instance

theorem library_iff (r : Ruleset g) : Accepts g (ref "library") ws ↔ ∃ l : Library, ws = [l.name] := by
  simp only [reference r.1,library,choice,literal_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨.channel,rfl⟩
    · exact ⟨.publication,rfl⟩
    · exact ⟨.transaction,rfl⟩
  · rintro ⟨l,rfl⟩
    cases l <;> simp [Library.name]

private theorem following (key) :
    Accepts g (literal key ⋅ token "NAME") ws ↔ ∃ n, ws = [key,n] ∧ Header.Name n := by
  simp only [keyword,name_iff]
  exact ⟨fun ⟨_,e,n,h,p⟩ => ⟨n,h ▸ e,p⟩,fun ⟨n,e,p⟩ => ⟨_,e,n,rfl,p⟩⟩

theorem target_iff (r : Ruleset g) : Accepts g target ws ↔ Import.Line ("import" :: ws) := by
  simp only [target,choice,library_iff r,filename,parameter,qualified,qualifier,
    sequence (a := token "PATH"),sequence (a := token "MODULE"),path_iff,module_iff,optional,following]
  constructor
  · rintro (⟨l,rfl⟩ | ⟨_,_,rfl,⟨n,rfl,path⟩,rest⟩ | ⟨n,rfl,named⟩ | ⟨_,_,rfl,⟨n,rfl,dotted⟩,a,rfl,alias⟩)
    · exact .lib l
    · rcases rest with rfl | ⟨a,rfl,named⟩
      · exact .file path
      · exact .qualified (.inl path) named
    · exact .parameter named
    · exact .qualified (.inr dotted) alias
  · intro h
    cases h with
    | lib l => exact .inl ⟨l,rfl⟩
    | file p => exact .inr (.inl ⟨[_],[],rfl,⟨_,rfl,p⟩,.inl rfl⟩)
    | parameter n => exact .inr (.inr (.inl ⟨_,rfl,n⟩))
    | qualified name alias =>
      rcases name with path|dotted
      · exact .inr (.inl ⟨[_],_,rfl,⟨_,rfl,path⟩,.inr ⟨_,rfl,alias⟩⟩)
      · exact .inr (.inr (.inr ⟨[_],_,rfl,⟨_,rfl,dotted⟩,_,rfl,alias⟩))

theorem line_iff (r : Ruleset g) :
    Accepts g (ref "import-line") ts ↔ ∃ ws, Import.Line ws ∧ ts = ws ++ ["\n"] := by
  rw [reference r.2,command,keyword]
  simp only [sequence (a := target),target_iff r,newline_iff]
  constructor
  · rintro ⟨_,rfl,ws,_,rfl,eligible,rfl⟩
    exact ⟨_,eligible,rfl⟩
  · rintro ⟨ws,eligible,rfl⟩
    have starts : ∃ tail, ws = "import" :: tail := by cases eligible <;> exact ⟨_,rfl⟩
    obtain ⟨ws,rfl⟩ := starts
    exact ⟨_,rfl,ws,_,rfl,eligible,rfl⟩

theorem physical_iff (r : Ruleset g) : Accepts g (ref "import-line") (ws ++ ["\n"]) ↔ Import.Line ws := by
  rw [line_iff r]; simp

theorem bare_iff (r : Ruleset g) :
    (Accepts g (ref "import-line") ["import",n,"\n"] ∧ (Import.Path n → Import.Relative n)) ↔
      ∃ item, Vive.Frontend.Inputs.importItem loc n = .ok item := by
  rw [←Import.bare_iff]
  exact and_congr (physical_iff (ws := ["import",n]) r) Iff.rfl

theorem dependency_iff (r : Ruleset g) (found : Vive.Source.FileImport.parse? n ws = some d) :
    Accepts g (ref "import-line") (ws ++ ["\n"]) ↔ Import.Target d :=
  (physical_iff r).trans (Import.listed_iff found)

theorem parameter_iff (r : Ruleset g) :
    Accepts g (ref "import-line") ["import","proc",n,"\n"] ↔ Header.Name n := by
  refine (physical_iff (ws := ["import","proc",n]) r).trans ⟨?_,.parameter⟩
  intro h
  generalize e : ["import","proc",n] = ws at h
  cases h <;> simp_all

/-- A lexically named dependency reported by file discovery has
    the import-line derivation at its exact physical row. -/
theorem discovered (r : Ruleset g) (hit : d ∈ Vive.Source.fileImports text none) (name : Import.Target d) :
    ∃ row words, (Vive.Source.Rows.all text)[d.line-1]? = some row ∧ ¬Comments.Masked text row.number ∧
      Unicode.Sentence row.slice.toString.toList words ∧ Import.Form row.number words d ∧
      Accepts g (ref "import-line") (words ++ ["\n"]) := by
  obtain ⟨row,at_,active,ws,lex,shape⟩ := (Import.member_iff text).mp hit
  exact ⟨_,_,at_,active,lex,shape,(dependency_iff r ((Import.form_iff _).mpr shape)).mpr name⟩

end Imports
end ViveProofs.CoreSyntax.Ebnf
