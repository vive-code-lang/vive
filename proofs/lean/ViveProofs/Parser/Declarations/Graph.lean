-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Trees

/-! A captured graph unit carries a place companion when a typed head
or an explicit frame header selects that reader. With no companion,
its value tree is the output of the ordinary module reader over the
strict lexer, including every occurrence recorded for import resolution. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Token ParsedModule lex readGraphUnit parseModule)
open Vive.Surface.Frame (explicitModule typedHeads)
open Vive.Surface.Parser (valueTokens parseParts)
open Grammar.Lexer (Scan lex_ok_iff valueTokens_iff)

theorem tokens_of_lex (h : lex path text 1 = .ok ts) : valueTokens path text p = .ok ts := by
  simp [valueTokens,h,pure,Except.pure]

theorem strict_of_untyped (h : valueTokens path text places = .ok ts) (untyped : ¬typedHeads ts) :
    lex path text 1 = .ok ts := by
  rcases valueTokens_iff.mp h with strict | ⟨_,_,fallback⟩
  · exact lex_ok_iff.mpr strict
  · exact (untyped fallback.typed).elim

private theorem raw : readGraphUnit path text file = .ok (m,none) ↔
    ¬explicitModule text ∧ ∃ ts t, lex path text 1 = .ok ts ∧ ¬typedHeads ts ∧
      ModuleForm parserBodies path .source (start path ts) m t := by
  unfold readGraphUnit Vive.Surface.readModuleFile
  simp only [show (Vive.Surface.ModuleRole.source == .source) = true from rfl,Bool.true_or,Bool.true_and,↓reduceIte]
  by_cases ex : explicitModule text
  · simp [ex,except_bind_ok,pure,Except.pure]
  simp only [if_neg ex,except_bind_ok,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,ts,lexed,parts,read,rfl,no⟩
    have untyped : ¬typedHeads ts := by intro bad; simp [bad] at no
    rw [Bool.eq_false_iff.mpr untyped,parseParts_iff] at read
    obtain ⟨⟨t,form⟩,_⟩ := read
    exact ⟨ex,ts,t,strict_of_untyped lexed untyped,untyped,form⟩
  · rintro ⟨_,ts,t,strict,untyped,form⟩
    refine ⟨(),True.intro,ts,tokens_of_lex strict,{values := m,places := initialPlaces (some file)},?_,rfl,if_neg untyped⟩
    rw [Bool.eq_false_iff.mpr untyped,parseParts_iff]
    exact ⟨⟨t,form⟩,rfl⟩

theorem graph_value_iff : readGraphUnit path text file = .ok (m,none) ↔
    ¬explicitModule text ∧ ∃ ts, lex path text 1 = .ok ts ∧ ¬typedHeads ts ∧ parseModule path text = .ok m := by
  rw [raw]
  constructor
  · rintro ⟨ex,ts,t,lexed,untyped,form⟩
    exact ⟨ex,ts,lexed,untyped,parseModule_iff.mpr ⟨ts,t,tokens_of_lex lexed,form⟩⟩
  · rintro ⟨ex,ts,lexed,untyped,parsed⟩
    obtain ⟨tokens,t,chosen,form⟩ := parseModule_iff.mp parsed
    cases Except.ok.inj (chosen.symm.trans (tokens_of_lex lexed))
    exact ⟨ex,ts,t,lexed,untyped,form⟩

theorem graph_distinct (h : readGraphUnit path text file = .ok (m,none)) : Distinct m.declarations.toList := by
  obtain ⟨_,_,_,_,parsed⟩ := graph_value_iff.mp h
  exact parseModule_distinct parsed

def GraphValue (path text : String) (out : ParsedModule) : Prop :=
  ¬explicitModule text ∧ ∃ ts t, Scan false path (.atPosition 1 1) text.toList (.ok ts.toList) ∧
    ¬typedHeads ts ∧ ModuleForm valueBodies path .source (start path ts) out t

theorem graph_tree_iff : readGraphUnit path text file = .ok (m,none) ∧ WithoutFrames m.declarations.toList ↔
    GraphValue path text m := by
  rw [raw]
  have ordinary {ts} (lexed : lex path text 1 = .ok ts) : Parser.Ordinary (start path ts) := Parser.Ordinary.ofLex lexed rfl
  constructor
  · rintro ⟨⟨ex,ts,t,lexed,untyped,form⟩,valid⟩
    exact ⟨ex,ts,t,lex_ok_iff.mp lexed,untyped,(module_tree (ordinary lexed)).mp ⟨form,valid⟩⟩
  · rintro ⟨ex,ts,t,scan,untyped,form⟩
    have lexed := lex_ok_iff.mpr scan
    obtain ⟨parsed,valid⟩ := (module_tree (ordinary lexed)).mpr form
    exact ⟨⟨ex,ts,t,lexed,untyped,parsed⟩,valid⟩

theorem graph_syntax (h : readGraphUnit path text file = .ok (m,none)) (ordinary : Plain m.declarations.toList)
    (ok : ProgramRules g) : Grammar.Lexer.Syntax g "program" path text .value := by
  obtain ⟨_,_,lexed,_,parsed⟩ := graph_value_iff.mp h
  simpa [readerProfile,lexed] using parseModule_syntax parsed ordinary ok

end ViveProofs.Parser.Declarations
