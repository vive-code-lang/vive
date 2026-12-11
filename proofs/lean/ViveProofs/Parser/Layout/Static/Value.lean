-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Expression
import ViveProofs.Parser.Logical.Layer
import ViveProofs.Parser.Family.Table

/-! Conditional and membership expressions use ordinary logical
    precedence. The evaluator selects a branch after parsing. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Frame.StaticWord (value eval)

def input (path : String) (ts : Array Token) (site : Site) : Cursor :=
  {path,tokens:=(Frame.StaticWord.arguments ts).push (((ts.back?.map Token.toSite).getD site).token "<eof>"),logicalFrame:=true}

def Term (s : Cursor) (e : Expr) :=
  ∃ t, Logical.Layer ReadExpr (Reads block) 1 s e t Logical.weight ∧ (token t).text = "<eof>"

private theorem term_iff (logical : s.logicalFrame = true) :
    (∃ t, Pass.finish (expression <* expect "<eof>") s = .ok (e,t)) ↔ Term s e := by
  have parsed (u : Cursor) := Logical.layerAt_iff (t:=u) (m:=1) (score:=Logical.weight) (e:=e) logical (fun _ _ => rfl)
  simp only [Family.end_check, Term]
  constructor
  · rintro ⟨_,u,raw,end_,_⟩; exact ⟨u,(parsed _).mp raw,end_⟩
  · rintro ⟨u,expr,end_⟩; exact ⟨_,u,(parsed _).mpr expr,end_,rfl⟩

def Value (books : Frame.DeclarationFamily.BookSource) (path : String) (ts : Array Token) (site : Site) (v : Int) :=
  ∃ e, Term (input path ts site) e ∧ Evaluates books path e v

theorem value_iff : value books path ts site = .ok v ↔ Value books path ts site v := by
  change (Pass.finish (expression <* expect "<eof>") (input path ts site) >>= _) = .ok v ↔ _
  simp only [bind_result,Prod.exists,exists_and_right,term_iff (s:=input path ts site) rfl,eval_iff,Value]

theorem Value.fits (h : Value books path ts site v) : Fits v := h.choose_spec.2.fits

end ViveProofs.Parser.Layout.Static
