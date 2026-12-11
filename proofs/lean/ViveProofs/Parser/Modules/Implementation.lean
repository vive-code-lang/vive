-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.ParserInput
import ViveProofs.Grammar.Lexer.Profiles
import ViveProofs.Parser.Declarations.Module

/-! A manifest gives each implementation a diagnostic filename and
    a physical path. The path of a successful lexical scan has no
    effect on the tokens or on the choice of reader. -/
namespace ViveProofs.Parser.Modules
open Vive.Surface
open Vive.Core.Result (bind_ok)
open Grammar.Lexer (Scan lexMixed_ok_iff valueTokens_iff)
open Vive.Surface.Parser (valueTokens parseParts)
open Declarations (parseModule_iff parseParts_iff initialPlaces)

private theorem relabel (h : Scan mode path site src (.ok ts)) : Scan mode label site src (.ok ts) := by
  generalize ok : Except.ok ts = result at h
  induction h generalizing ts with
  | eof => exact .eof
  | reject _ => cases ok
  | @consume c cs piece rest site result best live tail ih =>
    cases result with
    | error _ => cases ok
    | ok tokens => exact .consume best live (ih rfl)

private theorem mixed_tokens (ok : valueTokens file text enabled = .ok ts) : lexFrame file text 1 = .ok ts := by
  apply lexMixed_ok_iff.mpr
  rcases valueTokens_iff.mp ok with strict | ⟨_,mixed_,_⟩
  · exact strict.mixed
  · exact mixed_

private theorem plain_tokens (no : (enabled && Frame.typedHeads ts) = false) :
    valueTokens file text enabled = .ok ts ↔ valueTokens file text = .ok ts := by
  cases enabled with
  | false => rfl
  | true =>
    have absent : ¬Frame.typedHeads ts := by simpa using no
    have plain (p : Bool) : ¬Grammar.Lexer.Fallback ts p := fun f => absent f.typed
    simp only [valueTokens_iff,Grammar.Lexer.ParserInput,plain,and_false,or_false]

private theorem frame_tokens (tokens : lexFrame file text 1 = .ok ts) (typed : Frame.typedHeads ts) :
    valueTokens file text true = .ok ts := by
  cases strict : lex file text 1 with
  | ok ordinary =>
    have same := Grammar.Lexer.lexMixed_of_lex strict
    cases Except.ok.inj (same.symm.trans tokens)
    simp [valueTokens,strict,pure,Except.pure]
  | error e =>
    apply valueTokens_iff.mpr
    exact .inr ⟨⟨e,Grammar.Lexer.lex_error_iff.mp strict⟩,lexMixed_ok_iff.mp tokens,
      Grammar.Lexer.hasPlaceHead_iff.mp typed⟩

def Implementation (file text path : String) (u : ParsedModule) (p : Option Frame.Pending) : Prop :=
  match p with
  | some frame => Frame.isModule text ∧ readModuleParts file text (some path) .implementation = .ok ⟨u,frame⟩
  | none => ¬Frame.isModule text ∧ parseModule file text .implementation = .ok u

private theorem classification (explicit_ : ¬Frame.explicitModule text) (input : lexFrame file text 1 = .ok ts) :
    Frame.isModule text = ((Preamble.name? text false).isSome && Frame.typedHeads ts) := by
  have same : lexFrame "" text 1 = .ok ts := lexMixed_ok_iff.mpr (relabel (lexMixed_ok_iff.mp input))
  simp [Frame.isModule,explicit_,same,Except.toOption]

private theorem sound (ok : readModuleFile file text path .implementation = .ok (u,p)) :
    Implementation file text path u p := by
  unfold Implementation
  unfold readModuleFile at ok
  simp only [show (ModuleRole.implementation == .source) = false from rfl,
    Bool.false_or,Bool.false_eq_true,↓reduceIte] at ok
  by_cases explicit_ : Frame.explicitModule text
  · rw [if_pos explicit_] at ok
    obtain ⟨⟨values,frame⟩,parts,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    exact ⟨by simp [Frame.isModule,explicit_],parts⟩
  simp only [if_neg explicit_,pure_bind] at ok
  obtain ⟨ts,input,ok⟩ := bind_ok ok
  obtain ⟨⟨values,frame⟩,read,ok⟩ := bind_ok ok
  have chosen := classification explicit_ (mixed_tokens input)
  rw [←chosen] at read ok
  cases role : Frame.isModule text <;> simp only [role,Bool.false_eq_true,↓reduceIte] at read ok
  · cases Except.ok.inj ok
    obtain ⟨⟨t,form⟩,_⟩ := parseParts_iff.mp read
    exact ⟨by simp [role],parseModule_iff.mpr
      ⟨ts,t,(plain_tokens (chosen.symm.trans role)).mp input,form⟩⟩
  · cases Except.ok.inj ok
    refine ⟨rfl,?_⟩
    simpa [readModuleParts,explicit_,mixed_tokens input,bind,Except.bind] using read

/-- Selecting and reading a package file from a shared token stream
    accepts exactly the declarations of the independent readers. -/
theorem implementation_iff : readModuleFile file text path .implementation = .ok (u,p) ↔
    Implementation file text path u p := by
  refine ⟨sound,?_⟩
  intro h
  unfold readModuleFile
  simp only [show (ModuleRole.implementation == .source) = false from rfl,
    Bool.false_or,Bool.false_eq_true,↓reduceIte]
  by_cases explicit_ : Frame.explicitModule text
  · rw [if_pos explicit_]
    cases p with
    | none => exact (h.1 (by simp [Frame.isModule,explicit_])).elim
    | some frame => rw [h.2]; rfl
  simp only [if_neg explicit_,pure_bind]
  cases p with
  | none =>
    obtain ⟨ts,t,tokens,form⟩ := parseModule_iff.mp h.2
    have choice := classification explicit_ (mixed_tokens tokens)
    have ordinary := choice.symm.trans (Bool.eq_false_iff.mpr h.1)
    have read : parseParts file ts .implementation (some path) false =
        .ok ⟨u,initialPlaces (some path)⟩ :=
      parseParts_iff.mpr ⟨⟨t,form⟩,rfl⟩
    rw [(plain_tokens ordinary).mpr tokens]
    simp [bind,Except.bind,ordinary,read,pure,Except.pure]
  | some frame =>
    have read := h.2
    simp only [readModuleParts,if_neg explicit_,pure_bind] at read
    obtain ⟨ts,tokens,read⟩ := bind_ok read
    have choice := (classification explicit_ tokens).symm.trans h.1
    obtain ⟨yes,typed⟩ := Bool.and_eq_true_iff.mp choice
    simp [yes,typed,frame_tokens tokens typed,read,bind,Except.bind,pure,Except.pure]

end ViveProofs.Parser.Modules
