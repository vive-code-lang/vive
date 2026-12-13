-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Substitution
import ViveProofs.Parser.Headers.Defaults

/-! A reusable named signature carries the checked portion after
    the name and before the sentinel. It introduces no expression. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Token Cursor validName lexFrame)
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Header Signatures readSignature checkSignature signature signatureTokens)
open Declarations (except_bind_ok)

def label (ts : Array Token) := ts[1]?.getD ts.back!
def parametersOf (ts : Array Token) := ts.extract 2 (ts.size-1)

def template (ts : Array Token) := ts.set! 0 ((label ts).toSite.token "fn")

def SignatureOnly (path : String) (defaults : PlaceTypes) (ts : Array Token) (h : Header) :=
  ∃ t, Procedure false none defaults {path,tokens := ts} h t ∧ t.pos = t.tokens.size

theorem readSignature_iff : readSignature path ts defaults = .ok h ↔ SignatureOnly path defaults ts h := by
  simp only [readSignature,SignatureOnly,except_bind_ok,Prod.exists,finish_iff,parseHeader_iff]
  constructor
  · rintro ⟨a,t,read,result⟩
    by_cases last : t.pos = t.tokens.size
    · simp [last,pure,Except.pure,bind,Except.bind] at result
      exact ⟨t,result ▸ read,last⟩
    · simp [last,Vive.Surface.failAt,bind,Except.bind] at result
  · rintro ⟨t,read,last⟩
    exact ⟨h,t,read,by simp [last,pure,Except.pure,bind,Except.bind]⟩

theorem SignatureOnly.plain (read : SignatureOnly path defaults ts h) : h.expression = #[] := by
  obtain ⟨_,⟨_,_,_,_,body⟩,last⟩ := read
  cases body with
  | state _ states => cases states; rfl
  | places _ slots =>
    obtain ⟨_,_,_,tail⟩ := slots
    cases tail with
    | end_ _ => rfl
    | expression _ =>
      simp only [advance] at last
      simp [assembly,last]

def Template (path : String) (defaults : PlaceTypes) (ts : Array Token) (out : String × Array Token) :=
  validName (label ts).text ∧ ∃ h,
    SignatureOnly path defaults (template ts) h ∧ ((label ts).text,parametersOf (template ts)) = out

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
  unfold checkSignature Vive.Surface.Frame.Logical.signatureHeader Template
  unfold template label parametersOf
  by_cases valid : validName (ts[1]?.getD ts.back!).text
  · simp only [valid,↓reduceIte,true_and,pure_bind,checked,readSignature_iff]
  · simp [valid,Vive.Surface.failAt,bind,Except.bind]

theorem reusable_iff :
    signature path line text defaults table = .ok out ↔ Reusable path line text defaults table out := by
  simp only [signature, signatureTokens, except_bind_ok, lexFrame, Grammar.Lexer.lexMixed_ok_iff,
    Reusable, Scanned, grouped_iff, template_iff]

theorem Template.valid (h : Template path defaults ts pair) : validName pair.1 := by
  obtain ⟨v,_,_,rfl⟩ := h
  exact v

theorem Reusable.unique (a : Reusable path line text defaults table x) (b : Reusable path line text defaults table y) : x = y :=
  Except.ok.inj ((reusable_iff.mpr a).symm.trans (reusable_iff.mpr b))

/-- Both module readers install the same declarations for later headers. -/
def ScopeUpdate (s : Vive.Surface.Frame.HeaderScope) (path : String) (ts : Array Token)
    (out : Vive.Surface.Frame.HeaderScope) :=
  if Direct.word ts 1 = some ":" ∨ Direct.word ts 1 = some "edit" ∧ Direct.word ts 2 = some ":" then
    ∃ d t, SignatureDefaults s.defaults {path,tokens := ts} d t ∧ {s with defaults := d} = out
  else
    ∃ expanded name sig, Grouped s.signatures s.defaults ts expanded ∧ Template path s.defaults expanded (name,sig) ∧
      ¬s.signatures.contains name ∧ {s with signatures := s.signatures.insert name sig} = out

theorem scope_iff : Vive.Surface.Frame.Logical.signatureScope s path ts = .ok out ↔ ScopeUpdate s path ts out := by
  unfold Vive.Surface.Frame.Logical.signatureScope Vive.Surface.Frame.Logical.isDefaults ScopeUpdate
  simp only [Bool.or_eq_true,Bool.and_eq_true,Direct.word_test]
  split
  · simp [except_bind_ok,Prod.exists,finish_iff,signature_defaults_iff,pure,Except.pure,Except.ok.injEq]
  · simp [signatureTokens,except_bind_ok,Prod.exists,template_iff,grouped_iff,and_assoc,exists_and_left]
    refine exists_congr fun expanded => and_congr_right fun _ => exists_congr fun name =>
      exists_congr fun sig => and_congr_right fun _ => ?_
    cases eq : s.signatures.contains name <;> simp [Vive.Surface.failAt,pure,Except.pure,Functor.map,Except.map]

open Vive.Surface.Frame (PublishedInputs)
open Vive.Surface.Frame.Logical (publishInputs)
open Vive.Surface.Frame.Logical.InputGroup (eligible)

private theorem checkedInputs_iff : PublishedInputs.check ps = .ok inputs ↔ ps = inputs.val := by
  unfold PublishedInputs.check
  constructor
  · split
    · intro eq; exact congrArg Subtype.val (Except.ok.inj eq)
    · intro eq; cases eq
  · rintro rfl
    simp [inputs.property]

/-- The declaring scope resolves new inputs and preserves each input
    already bound by an earlier public declaration. -/
def Published (path : String) (ts : Array Token) (defaults : PlaceTypes) (resolve : String → String) (out : PublishedInputs) :=
  eligible (parametersOf ts) ∧ ∃ h, SignatureOnly path defaults ts h ∧
    (h.inputs.map fun p => if p.captured then p else {p with ty := resolve p.ty, captured := true}) = out.val

theorem publishInputs_iff : publishInputs path ts defaults resolve = .ok out ↔ Published path ts defaults resolve out := by
  unfold publishInputs Published parametersOf
  cases eligible (ts.extract 2 (ts.size - 1)) <;>
    simp [except_bind_ok,readSignature_iff,checkedInputs_iff,Vive.Surface.failAt]

end ViveProofs.Parser.Headers
