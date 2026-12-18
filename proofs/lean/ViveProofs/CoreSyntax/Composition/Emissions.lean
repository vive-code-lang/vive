-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Program
import ViveProofs.CoreSyntax.Composition.Embedding
import ViveProofs.CoreSyntax.Composition.Envelope

/-! A logical stretch contributes the lexed Surface tokens with their
    layout and angle roles. A physical interval contributes its
    original rows as one terminal, justified by the linked grammars. -/
namespace ViveProofs.CoreSyntax.Composition
open Grammar (Rules Closed Sentence Derives)
open Ebnf (Reference)

abbrev Lexeme := Sum Vive.Surface.Token Interval

def Lexed (sg : Rules) (ctx : Context) (path : String) (p : Interval)
    (out : List Vive.Surface.Token) (name := "logical-program") :=
  ∃ ts layout marks, Vive.Surface.lex path p.text p.line = .ok ts ∧ ts.back?.map (·.text) = some "<eof>" ∧
    Grammar.Layout.Valid (Grammar.capturedWords ctx.privateSites ts.toList.dropLast) layout ∧ Grammar.Angles.Expansion layout marks ∧
    Derives (Grammar.Angles.rules sg) (Grammar.Angles.vocabulary (Grammar.Layout.Template.scope none layout)) (.ref name) marks ∧
    Derives sg (Grammar.Layout.Template.scope none layout) (.ref name) out ∧ out = marks.map Grammar.Angles.Mark.token

theorem lexed_iff : (∃ out, Lexed sg ctx path p out name) ↔
    Sentence sg name path p.text ctx.profile p.line := by
  constructor
  · rintro ⟨_,ts,ys,marks,scanned,eof,offside,exp,roles,spec,rfl⟩
    exact ⟨ts,scanned,eof,ys,offside,marks,exp,roles,spec⟩
  · rintro ⟨ts,scanned,eof,ys,offside,marks,exp,roles,spec⟩
    exact ⟨_,ts,ys,marks,scanned,eof,offside,exp,roles,spec,rfl⟩

inductive Emits (sg cg : Rules) (ctx : Context) (path : String) (p : Interval) : List Lexeme → Prop
  | logical (ts : Lexed sg ctx path p xs) : Emits sg cg ctx path p (xs.map Sum.inl)
  | physical (src : Physical sg cg ctx path p) : Emits sg cg ctx path p [.inr p]
  | trivia (skip : Trivia path p.text) : Emits sg cg ctx path p []

theorem Emits.origin (h : Emits sg cg ctx path p tokens) : Declaration sg cg ctx path p ∨ Trivia path p.text := by
  cases h with
  | logical ts => exact .inl (.inr (lexed_iff.mp ⟨_,ts⟩))
  | physical src => exact .inl (.inl src)
  | trivia skip => exact .inr skip

theorem Emits.silent (h : Emits sg cg ctx path p tokens) (empty : ¬ Declaration sg cg ctx path p) : tokens = [] := by
  cases h with
  | logical ts => exact (empty (.inr (lexed_iff.mp ⟨_,ts⟩))).elim
  | physical src => exact (empty (.inl src)).elim
  | trivia _ => rfl

def admits (c : Closed sg) (r : Reference md) (ctx : Context) (path : String) (p : Interval) :=
  @decide _ (physical c r ctx path p)

def vocabulary (c : Closed sg) (r : Reference md) (ctx : Context) (path : String) :=
  sum Grammar.Layout.Template.spellings (admits c r ctx path)

theorem Declaration.emits (c : Closed sg) (env : Envelope sg) (r : Reference md)
    (h : Declaration sg r.rules ctx path p) : ∃ xs, Emits sg r.rules ctx path p xs ∧
      Derives (syntaxOf sg) (vocabulary c r ctx path) sequence_ xs := by
  rcases h with h | h
  · have ready : admits c r ctx path p := by simp [admits,h]
    have d := introduce (v := Grammar.Layout.Template.spellings) env.declared ready
    exact ⟨[.inr p],.physical h,.seq d .nil⟩
  · obtain ⟨ts,lex⟩ := lexed_iff.mpr h
    refine ⟨_,.logical lex,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,d,_⟩ := lex
    cases d with
    | ref found body =>
      cases Option.some.inj (found.symm.trans env.body)
      exact embed (Grammar.Layout.Template.project body) _

end ViveProofs.CoreSyntax.Composition
