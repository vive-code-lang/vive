-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Expression
import ViveProofs.Parser.Expression
import ViveProofs.Parser.Family.Table

/-! Conditional and membership expressions use ordinary logical
    precedence. The evaluator selects a branch after parsing. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Frame.StaticWord (value eval Constant isBoolean expectedBool)

def input (books : Frame.StaticWord.Scope) (path : String) (ts : Array Token) (site : Site) : Cursor :=
  {path, tokens := (Frame.StaticWord.arguments ts).push (((ts.back?.map Token.toSite).getD site).token "<eof>"),
   typeName? := books.types?, encoding? := books.encoding?, scalarEndpoint? := books.scalarEndpoint?}

def Term (s : Cursor) (e : Expr) :=
  ∃ t, Phrase 1 s e t ∧ (token t).text = "<eof>"

private theorem term_iff :
    (∃ t, Pass.finish (expression <* expect "<eof>") s = .ok (e,t)) ↔ Term s e := by
  simp only [Family.end_check, Term]
  constructor
  · rintro ⟨_,u,raw,end_,_⟩; exact ⟨u,phrase_iff.mp raw,end_⟩
  · rintro ⟨u,expr,end_⟩; exact ⟨_,u,phrase_iff.mpr expr,end_,rfl⟩

def Value (books : Frame.StaticWord.Scope) (path : String) (ts : Array Token) (site : Site) (v : Constant) :=
  ∃ source, Term (input books path ts site) source ∧
    let e := Frame.StaticWord.selections books source
    isBoolean e = .ok v.boolean ∧ hint books e = v.hint ∧ Evaluates books path e v.number

theorem value_iff : value books path ts site = .ok v ↔ Value books path ts site v := by
  change (Pass.finish (expression <* expect "<eof>") (input books path ts site) >>= _) = .ok v ↔ _
  simp only [bind_result,Prod.exists,exists_and_right,term_iff (s:=input books path ts site),Value]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  cases v
  cases isBoolean (Frame.StaticWord.selections books e) <;> simp [expectedBool,failAt,bind_result,eval_iff,plan_hint,pure,Except.pure]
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
