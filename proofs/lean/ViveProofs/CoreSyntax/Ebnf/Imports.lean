-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.ByteLayout
import ViveProofs.CoreSyntax.Ebnf.FrameSequence
import ViveProofs.CoreSyntax.Import.Targets
import ViveProofs.CoreSyntax.Import.Discover

/-! C0 imports, including the file groups admitted by the ordinary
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
def qualified := token "MODULE" ⋅ Rule.optional qualifier
def target := Rule.alt (ref "library") (.alt filename (.alt parameter qualified))
def file := Rule.alt (token "NAME") (token "PATH")
def grouped (key : String) := literal key ⋅ file ⋅ .many file
def public_ := literal "pub" ⋅ Rule.alt (literal "import" ⋅ token "PATH") (grouped "imports")
def command := Rule.alt (literal "import" ⋅ target) (.alt (grouped "imports") (.alt (grouped "providers") public_)) ⋅ token "NL"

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
  · rintro (⟨l,rfl⟩ | ⟨_,_,rfl,⟨n,rfl,path⟩,rest⟩ | ⟨n,rfl,named⟩ | ⟨_,_,rfl,⟨n,rfl,dotted⟩,rest⟩)
    · exact .lib l
    · rcases rest with rfl | ⟨a,rfl,named⟩
      · exact .file path
      · exact .qualified (.inl path) named
    · exact .parameter named
    · rcases rest with rfl | ⟨a,rfl,alias⟩
      · by_cases path : Import.Path n
        · exact .file path
        by_cases lib : ∃ l : Library, n = l.name
        · obtain ⟨l,rfl⟩ := lib; exact .lib l
        exact .named ⟨path,lib,dotted⟩
      · exact .qualified (.inr dotted) alias
  · intro h
    cases h with
    | lib l => exact .inl ⟨l,rfl⟩
    | named ok => exact .inr (.inr (.inr ⟨[_],[],rfl,⟨_,rfl,ok.2.2⟩,.inl rfl⟩))
    | file p => exact .inr (.inl ⟨[_],[],rfl,⟨_,rfl,p⟩,.inl rfl⟩)
    | parameter n => exact .inr (.inr (.inl ⟨_,rfl,n⟩))
    | qualified name alias =>
      rcases name with path|dotted
      · exact .inr (.inl ⟨[_],_,rfl,⟨_,rfl,path⟩,.inr ⟨_,rfl,alias⟩⟩)
      · exact .inr (.inr (.inr ⟨[_],_,rfl,⟨_,rfl,dotted⟩,.inr ⟨_,rfl,alias⟩⟩))

private theorem file_iff : Accepts g file ws ↔ ∃ w, ws = [w] ∧ (Header.Name w ∨ Import.Path w) := by
  simp only [file,choice,name_iff,path_iff,and_or_left,exists_or]

private theorem files_iff : Accepts g (grouped key) ws ↔ ∃ names, ws = key :: names ∧ Import.GroupNames names := by
  have repeated (xs) : Accepts g (.many file) xs ↔ ∀ x ∈ xs, Header.Name x ∨ Import.Path x := by
    rw [series (emit := fun x => [x]) (P := fun x => Header.Name x ∨ Import.Path x)
      (fun ts => file_iff.trans (by simp only [and_comm]))]
    simp
  simp only [grouped,keyword,sequence (a := file),file_iff,repeated]
  constructor
  · rintro ⟨_,rfl,_,_,rfl,⟨a,rfl,head⟩,rest⟩
    exact ⟨_,rfl,by simp,List.forall_mem_cons.mpr ⟨head,rest⟩⟩
  · rintro ⟨ns,rfl,valid⟩
    cases ns with
    | nil => exact (valid.1 rfl).elim
    | cons a rest =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid.2
      exact ⟨_,rfl,[a],rest,rfl,⟨a,rfl,head⟩,tail⟩

private theorem group_iff : (Accepts g (grouped "imports") ws ∨ Accepts g (grouped "providers") ws ∨ Accepts g public_ ws) ↔ ∃ line ds, Import.Group line ws ds := by
  simp only [choice,files_iff,public_,keyword,path_iff]
  constructor
  · rintro (⟨_,rfl,h⟩ | ⟨_,rfl,h⟩ | ⟨_,rfl,⟨_,rfl,_,rfl,h⟩ | ⟨_,rfl,h⟩⟩)
    · exact ⟨0,_,.plain h⟩
    · exact ⟨0,_,.provider h⟩
    · exact ⟨0,_,.file h⟩
    · exact ⟨0,_,.public_ h⟩
  · rintro ⟨_,_,h⟩
    cases h with
    | plain ok => exact .inl ⟨_,rfl,ok⟩
    | provider ok => exact .inr (.inl ⟨_,rfl,ok⟩)
    | file ok => exact .inr (.inr ⟨_,rfl,.inl ⟨_,rfl,_,rfl,ok⟩⟩)
    | public_ ok => exact .inr (.inr ⟨_,rfl,.inr ⟨_,rfl,ok⟩⟩)

theorem line_iff (r : Ruleset g) :
    Accepts g (ref "import-line") ts ↔ ∃ ws, Import.Directive ws ∧ ts = ws ++ ["\n"] := by
  rw [reference r.2,command,sequence]
  simp only [choice,group_iff,keyword,target_iff r,newline_iff]
  constructor
  · rintro ⟨ws,_,rfl,read,rfl⟩
    refine ⟨ws,?_,rfl⟩
    rcases read with ⟨_,rfl,ok⟩ | ok
    · exact .inl ok
    · exact .inr ok
  · rintro ⟨ws,ok,rfl⟩
    refine ⟨ws,_,rfl,?_,rfl⟩
    rcases ok with single | group
    · have starts : ∃ tail, ws = "import" :: tail := by cases single <;> exact ⟨_,rfl⟩
      obtain ⟨tail,rfl⟩ := starts
      exact .inl ⟨tail,rfl,single⟩
    · exact .inr group

theorem physical_iff (r : Ruleset g) : Accepts g (ref "import-line") (ws ++ ["\n"]) ↔ Import.Directive ws := by
  rw [line_iff r]; simp

theorem singular_iff (r : Ruleset g) :
    Accepts g (ref "import-line") ("import" :: ws ++ ["\n"]) ↔ Import.Line ("import" :: ws) :=
  (physical_iff (ws := "import" :: ws) r).trans (Import.singular ws)

theorem bare_iff (r : Ruleset g) :
    (Accepts g (ref "import-line") ["import",n,"\n"] ∧ (Import.Path n → Import.Relative n)) ↔
      Import.Named n ∨ ∃ item, Vive.Frontend.Inputs.importItem loc n = .ok item := by
  rw [←Import.bare_iff]
  exact and_congr (singular_iff (ws := [n]) r) Iff.rfl

theorem dependency_iff (r : Ruleset g) (found : Vive.Source.FileImport.parse? n ws = some d) :
    Accepts g (ref "import-line") (ws ++ ["\n"]) ↔ Import.Target d := by
  have starts : ∃ tail, ws = "import" :: tail := by cases (Import.form_iff n).mp found <;> exact ⟨_,rfl⟩
  obtain ⟨tail,rfl⟩ := starts
  exact (singular_iff r).trans (Import.listed_iff found)

theorem parameter_iff (r : Ruleset g) :
    Accepts g (ref "import-line") ["import","proc",n,"\n"] ↔ Header.Name n := by
  refine (singular_iff (ws := ["proc",n]) r).trans ⟨?_,.parameter⟩
  intro h
  generalize e : ["import","proc",n] = ws at h
  cases h <;> simp_all

/-- A lexically named dependency reported by file discovery has
    the import-line derivation at its exact physical row. -/
theorem discovered (r : Ruleset g) (hit : d ∈ Vive.Source.fileImports text none) (name : Import.Target d) :
    ∃ row raw words, (Vive.Source.Rows.all text)[d.line-1]? = some row ∧ ¬Comments.Masked text row.number ∧
      Unicode.Sentence row.slice.toString.toList raw ∧ Vive.Source.PathLiteral.read raw = .ok words ∧
      (Import.Form row.number words d ∨ ∃ ds, Import.Group row.number words ds ∧ d ∈ ds) ∧
      Accepts g (ref "import-line") (words ++ ["\n"]) := by
  obtain ⟨row,at_,_,ds,read,mem⟩ := (Import.member_iff text).mp hit
  rcases read with ⟨dep,⟨active,_,lex,_,decoded,shape⟩,rfl⟩ | ⟨active,_,_,lex,_,decoded,group⟩
  · have eq := List.mem_singleton.mp mem
    subst dep
    exact ⟨_,_,_,at_,active,lex,decoded,.inl shape,(dependency_iff r ((Import.form_iff _).mpr shape)).mpr name⟩
  · refine ⟨_,_,_,at_,active,lex,decoded,.inr ⟨ds,group,mem⟩,(physical_iff r).mpr ?_⟩
    exact .inr ⟨_,_,group⟩

end Imports
end ViveProofs.CoreSyntax.Ebnf
