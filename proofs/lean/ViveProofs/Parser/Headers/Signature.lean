-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Substitution
import ViveProofs.Parser.Headers.Defaults

/-! A reusable named signature carries the checked portion after
    the name and before the sentinel. It introduces no expression. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Token Cursor validName lexFrame)
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Signatures checkSignature signature signatureTokens signaturePlaces)
open Declarations (except_bind_ok)

def label (ts : Array Token) := ts[1]?.getD ts.back!
def parametersOf (ts : Array Token) := ts.extract 2 (ts.size-1)

def template (ts : Array Token) :=
  #[(label ts).toSite.token "fn",label ts] ++ parametersOf ts ++ #[ts.back!]

def containsBody (ts : Array Token) := (parametersOf ts).any (fun t => t.text == "=" || t.text == "=>")

def Template (path : String) (defaults : PlaceTypes) (ts : Array Token) (out : String × Array Token) :=
  validName (label ts).text ∧ ¬ containsBody ts ∧ ∃ norm : Array Token, Direct.Normal (template ts) norm.toList ∧
    ∃ h t, Procedure none defaults {path,tokens := norm} h t ∧ ((label ts).text,parametersOf norm) = out

def Reusable (path : String) (line : Nat) (text : String) (defaults : PlaceTypes) (table : Signatures)
    (out : String × Array Token) :=
  ∃ ts, Scanned path line text ts ∧ ∃ expanded, Grouped table defaults ts expanded ∧ Template path defaults expanded out

private theorem checked (m : Except String α) (answer : β) :
    (do discard m; return answer) = .ok out ↔ ∃ a, m = .ok a ∧ answer = out := by
  cases m with
  | ok a =>
    constructor
    · intro h; exact ⟨a,rfl,Except.ok.inj h⟩
    · rintro ⟨_,_,rfl⟩; rfl
  | error e =>
    constructor
    · intro h; cases h
    · rintro ⟨_,no,_⟩; cases no

private theorem template_iff :
    checkSignature path ts defaults = .ok out ↔ Template path defaults ts out := by
  unfold checkSignature Template
  simp only [←Direct.normalize_iff,exists_eq_left']
  unfold containsBody template label parametersOf Vive.Surface.Frame.Logical.hasBodyMarker
  by_cases valid : validName (ts[1]?.getD ts.back!).text
  · by_cases body : (ts.extract 2 (ts.size-1)).any (fun t => t.text == "=" || t.text == "=>")
    · simp only [valid,body,↓reduceIte,true_and,not_true,false_and]
      simp [Vive.Surface.failAt,bind,Except.bind,pure,Except.pure]
    · simp only [valid,body,Bool.false_eq_true,↓reduceIte,true_and,not_false_eq_true,pure_bind]
      rw [checked]
      simp only [Prod.exists,finish_iff,parseHeader_iff]
  · simp [valid,Vive.Surface.failAt,bind,Except.bind]

theorem reusable_iff :
    signature path line text defaults table = .ok out ↔ Reusable path line text defaults table out := by
  simp only [signature, signatureTokens, except_bind_ok, lexFrame, Grammar.Lexer.lexMixed_ok_iff,
    Reusable, Scanned, grouped_iff, template_iff]

theorem Template.valid (h : Template path defaults ts pair) : validName pair.1 := by
  obtain ⟨v,_,_,_,_,_,_,rfl⟩ := h
  exact v

theorem Reusable.unique (a : Reusable path line text defaults table x) (b : Reusable path line text defaults table y) : x = y :=
  Except.ok.inj ((reusable_iff.mpr a).symm.trans (reusable_iff.mpr b))

/-- Both module readers install the same declarations for later headers. -/
def ScopeUpdate (s : Vive.Surface.Frame.HeaderScope) (path : String) (ts : Array Token)
    (out : Vive.Surface.Frame.HeaderScope) :=
  if Direct.word ts 1 = some ":" then
    let start : Cursor := {path,tokens := ts}
    (token start).text = "signature" ∧ (token (advance start)).text = ":" ∧
    ∃ xs table t, Groups ["<eof>"] .places {} (Vive.Surface.Frame.Logical.declarationGroups (advance (advance start))) xs t ∧
      Extension s.defaults.named xs table ∧ {s with defaults.named := table} = out
  else
    ∃ expanded name sig, Grouped s.signatures s.defaults ts expanded ∧ Template path s.defaults expanded (name,sig) ∧
      ¬s.signatures.contains name ∧ {s with signatures := s.signatures.insert name sig} = out

theorem scope_iff : Vive.Surface.Frame.Logical.signatureScope s path ts = .ok out ↔ ScopeUpdate s path ts out := by
  unfold Vive.Surface.Frame.Logical.signatureScope ScopeUpdate
  simp only [Direct.word_test]
  split
  · simp only [except_bind_ok,Prod.exists,finish_iff,signature_defaults_iff,pure,Except.pure,Except.ok.injEq]
    simp only [and_assoc,exists_and_left,exists_eq_left']
    constructor
    · rintro ⟨kw,colon,_,t,⟨xs,fields,table,added,rfl⟩,eq⟩
      exact ⟨kw,colon,xs,table,t,fields,added,eq⟩
    · rintro ⟨kw,colon,xs,table,t,fields,added,eq⟩
      exact ⟨kw,colon,_,t,⟨xs,fields,table,added,rfl⟩,eq⟩
  · simp [signatureTokens,except_bind_ok,Prod.exists,template_iff,grouped_iff,and_assoc,exists_and_left]
    refine exists_congr fun expanded => and_congr_right fun _ => exists_congr fun name =>
      exists_congr fun sig => and_congr_right fun _ => ?_
    cases eq : s.signatures.contains name <;> simp [Vive.Surface.failAt,pure,Except.pure,Functor.map,Except.map]

end ViveProofs.Parser.Headers
