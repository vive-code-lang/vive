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
   values? := some {operation? := books.bindCast?},
   typeName? := books.types?, encoding? := books.encoding?, scalarEndpoint? := books.scalarEndpoint?}

def Term (s : Cursor) (e : Expr) :=
  ∃ t, Phrase 1 s e t ∧ (token t).text = "<eof>"

private theorem term_iff :
    (∃ t, Pass.finish (expression <* expect "<eof>") s = .ok (e,t)) ↔ Term s e := by
  simp only [Family.end_check, Term]
  constructor
  · rintro ⟨_,u,raw,end_,_⟩; exact ⟨u,phrase_iff.mp raw,end_⟩
  · rintro ⟨u,expr,end_⟩; exact ⟨_,u,phrase_iff.mpr expr,end_,rfl⟩

private abbrev Answer := Except Site Bool

private theorem check_map (k : Answer → Answer) (err : ∀ s, k (.error s) = .error s)
    (closed : Option Frame.StaticWord.Scope) (e : Expr) (num bool : Answer) :
    k (isBoolean.check closed e num bool) = isBoolean.check closed e (k num) (k bool) := by
  cases e <;> simp only [isBoolean.check]
  case field owner key =>
    split
    · exact check_map k err closed owner _ _
    · split <;> first | rfl | apply err
  case unary op x =>
    split
    · rw [check_map k err closed x,err]
    · exact check_map k err closed x _ _
  case binary op x y =>
    have left := check_map k err closed x
    cases isBoolean.check closed y (.ok false) (.ok true) <;> dsimp only
    all_goals repeat' first | rfl | rw [left] | rw [err] | split
  case call t args =>
    split <;> split <;> simp only [bind_pure,pure_bind]
    all_goals
      cases args.attach.mapM (fun arg => isBoolean.check closed arg.val (.ok false) (.ok true)) with
      | error site => exact err site
      | ok types =>
        simp only [bind,Except.bind]
        repeat' first | rfl | apply err | split
  all_goals split <;> first | rfl | apply err
termination_by sizeOf e

private theorem routed (closed : Option Frame.StaticWord.Scope) (e : Expr) (num bool : Answer) :
    isBoolean.check closed e num bool = (isBoolean e closed >>= fun b => if b then bool else num) :=
  (check_map (fun result => result >>= fun b => if b then bool else num) (fun _ => rfl)
    closed e (.ok false) (.ok true)).symm

/-- Refusals in either operand precede the operator's own type check.
    The first operand wins if both are invalid. -/
theorem boolean_binary (closed : Option Frame.StaticWord.Scope) (op : Token) (x y : Expr) :
    isBoolean (.binary op x y) closed = (do
      let a ← isBoolean x closed
      let b ← isBoolean y closed
      if op.text == "&&" || op.text == "||" then
        if !a then .error x.site else if !b then .error y.site else .ok true
      else if op.text == "^" && b then .ok a
      else if op.text == ":" && !b then .error y.site
      else .ok (comparison? op.text).isSome) := by
  rw [isBoolean,isBoolean.check]
  have right : isBoolean.check closed y (.ok false) (.ok true) = isBoolean y closed := rfl
  simp only [routed closed x,right]
  cases isBoolean x closed <;> cases isBoolean y closed <;>
    simp only [bind,Except.bind] <;> repeat' first | rfl | split
  all_goals simp_all

def Value (books : Frame.StaticWord.Scope) (path : String) (ts : Array Token) (site : Site) (v : Constant) :=
  ∃ source, Term (input books path ts site) source ∧
    let e := Frame.StaticWord.selections source
    isBoolean e = .ok v.boolean ∧ hint books e = v.hint ∧ Evaluates books path e v.number

theorem value_iff : value books path ts site = .ok v ↔ Value books path ts site v := by
  simp only [value, Frame.StaticWord.parseExpr, Frame.StaticWord.constant]
  change (Pass.finish (expression <* expect "<eof>") (input books path ts site) >>= _) = .ok v ↔ _
  simp only [bind_result,Prod.exists,exists_and_right,term_iff (s:=input books path ts site),Value]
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
