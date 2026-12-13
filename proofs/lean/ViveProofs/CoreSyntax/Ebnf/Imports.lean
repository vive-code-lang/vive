-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.ByteLayout
import ViveProofs.CoreSyntax.Import.Discover

/-! The Core grammar describes the import words emitted after
    source selection and module resolution. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar (Rule Rules)
open Grammar.Rule (ref token literal)
open Vive.Std (Library)
local infixr:60 " ⋅ " => Rule.seq

theorem path_iff : Accepts g (token "PATH") ws ↔ ∃ w, ws = [w] ∧ Import.Path w := by
  rw [token_iff]
  simp only [vocabulary,Import.path_iff]

namespace Imports

def library := Rule.alt (literal "channel") (.alt (literal "publication") (literal "transaction"))
def qualifier := literal "as" ⋅ token "NAME"
def filename := token "PATH" ⋅ Rule.optional qualifier
def parameter := literal "proc" ⋅ token "NAME"
def target := Rule.alt (ref "library") (.alt filename parameter)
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

theorem target_iff (r : Ruleset g) : Accepts g target ws ↔ Import.Directive ("import" :: ws) := by
  simp only [target,choice,library_iff r,filename,parameter,qualifier,
    sequence (a := token "PATH"),path_iff,optional,following]
  constructor
  · rintro (⟨l,rfl⟩ | ⟨_,_,rfl,⟨n,rfl,path⟩,rest⟩ | ⟨n,rfl,named⟩)
    · exact .lib l
    · rcases rest with rfl | ⟨a,rfl,named⟩
      · exact .file path
      · exact .qualified path named
    · exact .parameter named
  · intro h
    cases h with
    | lib l => exact .inl ⟨l,rfl⟩
    | file p => exact .inr (.inl ⟨[_],[],rfl,⟨_,rfl,p⟩,.inl rfl⟩)
    | parameter n => exact .inr (.inr ⟨_,rfl,n⟩)
    | qualified path alias =>
      exact .inr (.inl ⟨[_],_,rfl,⟨_,rfl,path⟩,.inr ⟨_,rfl,alias⟩⟩)

theorem line_iff (r : Ruleset g) :
    Accepts g (ref "import-line") ts ↔ ∃ ws, Import.Directive ws ∧ ts = ws ++ ["\n"] := by
  rw [reference r.2,command,keyword]
  simp only [sequence,target_iff r,newline_iff]
  constructor
  · rintro ⟨_,rfl,_,_,rfl,ok,rfl⟩
    exact ⟨_,ok,rfl⟩
  · rintro ⟨ws,ok,rfl⟩
    have starts : ∃ tail, ws = "import" :: tail := by cases ok <;> exact ⟨_,rfl⟩
    obtain ⟨tail,rfl⟩ := starts
    exact ⟨_,rfl,tail,_,rfl,ok,rfl⟩

theorem physical_iff (r : Ruleset g) : Accepts g (ref "import-line") (ws ++ ["\n"]) ↔ Import.Directive ws := by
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

/-- Each discovered source import emits a grammatical Core directive
    with a corresponding visible declaration in the original file. -/
theorem discovered (r : Ruleset g) (hit : d ∈ Vive.Source.fileImports text none) :
    (∃ row ∈ Vive.Source.Rows.all text, Import.Introduced "<source>" text row d) ∧
      Accepts g (ref "import-line") (d.words ++ ["\n"]) := by
  obtain ⟨_,header,member⟩ := (Import.member_iff text).mp hit
  have source := header.origin member
  refine ⟨source,(physical_iff r).mpr ?_⟩
  obtain ⟨_,_,_,_,_,_,group,mem⟩ := source
  obtain ⟨_,batch⟩ := group.batch
  exact (batch.issued d (Array.mem_toList.mpr mem)).2.1

end Imports
end ViveProofs.CoreSyntax.Ebnf
