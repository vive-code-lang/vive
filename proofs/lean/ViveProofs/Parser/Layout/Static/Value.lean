-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Expression
import ViveProofs.Parser.Logical.Layer
import ViveProofs.Parser.Family.Table

/-! Conditional and membership expressions use ordinary logical
    precedence. The evaluator selects a branch after parsing. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Frame.StaticWord (value eval Constant isBoolean expectedBool)

def input (path : String) (ts : Array Token) (site : Site) : Cursor :=
  {path, tokens := (Frame.StaticWord.arguments ts).push (((ts.back?.map Token.toSite).getD site).token "<eof>"),
   scalarEndpoint? := Frame.StaticWord.scalarEndpoint?}

def Term (s : Cursor) (e : Expr) :=
  ∃ t, Logical.Layer ReadExpr 1 s e t Logical.weight ∧ (token t).text = "<eof>"

private theorem term_iff :
    (∃ t, Pass.finish (expression <* expect "<eof>") s = .ok (e,t)) ↔ Term s e := by
  have parsed (u : Cursor) := Logical.layerAt_iff (t:=u) (m:=1) (score:=Logical.weight) (s:=s) (e:=e) (fun _ _ => rfl)
  simp only [Family.end_check, Term]
  constructor
  · rintro ⟨_,u,raw,end_,_⟩; exact ⟨u,(parsed _).mp raw,end_⟩
  · rintro ⟨u,expr,end_⟩; exact ⟨_,u,(parsed _).mpr expr,end_,rfl⟩

def Value (books : Frame.DeclarationFamily.BookSource) (path : String) (ts : Array Token) (site : Site) (v : Constant) :=
  ∃ source, Term (input path ts site) source ∧
    let e := Frame.StaticWord.selections source
    isBoolean e = .ok v.boolean ∧ hint e = v.hint ∧ Evaluates books path e v.number

theorem value_iff : value books path ts site = .ok v ↔ Value books path ts site v := by
  change (Pass.finish (expression <* expect "<eof>") (input path ts site) >>= _) = .ok v ↔ _
  simp only [bind_result,Prod.exists,exists_and_right,term_iff (s:=input path ts site),Value]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  cases v
  cases isBoolean (Frame.StaticWord.selections e) <;> simp [expectedBool,failAt,bind_result,eval_iff,plan_hint,pure,Except.pure]
  constructor
  · rintro ⟨_,v,rfl,b,rep⟩
    exact ⟨b,rep,v⟩
  · rintro ⟨b,rep,v⟩
    exact ⟨_,v,rfl,b,rep⟩

theorem Value.fits (h : Value books path ts site v) : FitsRep v.hint.rep v.number := by
  obtain ⟨_,_,_,ty,read⟩ := h
  rw [←ty]
  exact read.fits

theorem condition_iff (v : Constant) :
    v.condition path site = .ok b ↔ v.boolean ∧ (v.number != 0) = b := by
  unfold Constant.condition
  split <;> simp_all [expectedBool,failAt,pure,Except.pure]

end ViveProofs.Parser.Layout.Static
