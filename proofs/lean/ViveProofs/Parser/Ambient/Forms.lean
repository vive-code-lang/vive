-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Ambient.Terms
import ViveProofs.Parser.Ambient.Formula
import ViveProofs.Grammar.Lexer.Scanning
import ViveProofs.CoreSyntax.Types.Expression

/-! Syntax of an entire ambient formula operand. Reconstruct the
    expression text, scan it, parse every expression and translate
    the resulting trees in order. The final sentinel is consumed. -/
namespace ViveProofs.Parser.Ambient
open Vive.Surface (Token Cursor Expr lexFrame)
open Vive.Source.Ambient (ambientFormulas ambientExpr)
open Vive.IEEE (Precision)
open CoreSyntax.Types (Each each_iff)
open Grammar.Lexer (Scan lexMixed_ok_iff)

def input (ts : Array Token) : Cursor := {path := "<ambient>",tokens := ts}

def scanned (words : List String) (ts : Array Token) :=
  Scan true "<ambient>" (.atPosition 1 1) (String.intercalate " " words).toList (.ok ts.toList)

theorem scanned.ordinary (h : scanned words ts) : Ordinary (input ts) :=
  Ordinary.ofMixed (lexMixed_ok_iff.mpr h) rfl

def Forms (p : Precision) (words : List String) (grouped : Bool) (first : Vive.IEEE.Expression) (rest : List Vive.IEEE.Expression) :=
  ∃ ts a as t, scanned words ts ∧ Terms grouped (input ts) (a,as) t ∧ Formula p a first ∧ Each (Formula p) as rest

private theorem each_formula : xs.mapM (ambientExpr p) = .ok ys ↔ Each (Formula p) xs ys := by
  rw [each_iff]
  exact ⟨fun h => h.imp fun _ _ _ e => formula e,fun h => h.imp fun _ _ _ e => e.read⟩

theorem forms_iff : ambientFormulas p words grouped = .ok (first,rest) ↔ Forms p words grouped first rest := by
  simp only [ambientFormulas,CoreSyntax.Header.bind_iff,result_map,result_pure,Except.ok.injEq,
    lexFrame,lexMixed_ok_iff,Prod.exists,formula_iff,each_formula,finish_iff]
  constructor
  · rintro ⟨ts,scan,a,as,t,read,v,hv,vs,hvs,eq⟩
    cases eq
    exact ⟨ts,a,as,t,scan,(terms_iff (scanned.ordinary scan)).mp read,hv,hvs⟩
  · rintro ⟨ts,a,as,t,scan,read,hv,hvs⟩
    exact ⟨ts,scan,a,as,t,(terms_iff scan.ordinary).mpr read,first,hv,rest,hvs,rfl⟩

theorem Forms.single (h : Forms p words false x xs) : xs = [] := by
  obtain ⟨_,a,as,_,_,terms,_,rest⟩ := h
  have one : as = [] := terms.single
  subst as
  cases rest
  rfl

end ViveProofs.Parser.Ambient
