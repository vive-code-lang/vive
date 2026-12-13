-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.CodeScope
import ViveProofs.Parser.Expression
import ViveProofs.Grammar.Lexer.Parentheses

namespace ViveProofs.Parser.Layout.CodeScope
open Vive
open Surface
open Frame.Logical.CodeScope

/-- Only literals, supplied lengths and exact arithmetic contribute digits.
    Neither a procedure nor a runtime place can supply a value. -/
inductive Constant (length? : Token → Option Nat) : Expr → Int → Prop
  | literal : Constant length? (.literal t n) n
  | length (field : f.text = "len") (path : Frame.catalogName? base = some t) (assigned : length? t = some n) :
      Constant length? (.field base f) n
  | binary (op : t.text ∈ ["+", "-", "*", "/", "%"]) (left : Constant length? a x)
      (right : Constant length? b y) (result : IntegerConstant.evaluate "" t x y false = .ok z) :
      Constant length? (.binary t a b) z

theorem computed_iff : Frame.Dimension.fold length? e = some w ↔ Constant length? e w := by
  constructor
  · intro hit
    induction e using Frame.Dimension.fold.induct generalizing w with
    | case1 t n =>
      cases Option.some.inj hit
      exact .literal
    | case2 n f =>
      simp [Frame.Dimension.fold,guard,bind,Option.bind_eq_some] at hit
      obtain ⟨sel,t,path,k,len,rfl⟩ := hit
      exact .length sel path len
    | case3 op x y ih jh =>
      by_cases supported : op.text ∈ ["+", "-", "*", "/", "%"]
      · simp [Frame.Dimension.fold,guard,supported,bind,Option.bind_eq_some] at hit
        obtain ⟨l,h,r,k,ok⟩ := hit
        cases value : IntegerConstant.evaluate "" op l r false <;> simp [value,Except.toOption] at ok
        subst w
        exact .binary supported (ih h) (jh k) value
      · simp [Frame.Dimension.fold,guard,supported] at hit
        cases hit
    | case4 t h k l => rw [Frame.Dimension.fold.eq_4 _ _ h k l] at hit; contradiction
  · intro w
    induction w with
    | literal => rfl
    | length key path len => simp [Frame.Dimension.fold,key,path,len,guard]
    | binary op _ _ result left right => simp [Frame.Dimension.fold,op,left,right,result,guard,Except.toOption]

theorem opener_iff : Formula.opener ts i ↔ i+1 < ts.size ∧
    ts[i]!.text = "{" ∧ ts[i+1]!.text = "(" ∧ Frame.Template.adjacent ts i := by
  unfold Formula.opener
  split
  · rename_i h
    have a := Grammar.Lexer.Parentheses.singleByte_eq ts[i].text (c:='{') (by decide) (by decide)
    have b := Grammar.Lexer.Parentheses.singleByte_eq ts[i+1].text (c:='(') (by decide) (by decide)
    rw [getElem!_pos ts i (by omega),getElem!_pos ts (i+1) h]
    simp only [Bool.and_eq_true,beq_iff_eq,a,b,h,true_and,and_assoc]
  · rename_i h
    simp [h]

theorem computed_name (hit : Formula.splice groups ts i = .ok (.join name width)) :
    ∃ stem start e t w, Formula.head? ts i = some (stem,start) ∧
      Phrase 1 {path:="",tokens:=ts,pos:=start} e t ∧
      (token t).text = "}" ∧ Constant (Frame.Dimension.length? groups) e w ∧
      0 ≤ w ∧ w < UInt64.size ∧ name = stem ++ toString w ∧ width = (advance t).pos - (i+1) := by
  unfold Formula.splice at hit
  split at hit
  · rename_i stem start hs
    dsimp only at hit
    split at hit
    · rename_i e done read
      split at hit
      · rename_i n eval
        split at hit
        · rename_i fit
          cases hit
          rw [finish_iff] at read
          change Reads (expression 1 >>= fun x => expect "}" >>= fun _ => pure x) _ _ _ at read
          simp [and_assoc,exists_and_left] at read
          obtain ⟨_,u,parsed,close,rfl,rfl⟩ := read
          have h := phrase_iff.mp parsed
          simp only [Bool.and_eq_true,decide_eq_true_eq] at fit
          exact ⟨_,_,_,u,n,hs,h,close,computed_iff.mp eval,fit.1,fit.2,rfl,rfl⟩
        · contradiction
      · contradiction
    · contradiction
  · cases hit

end ViveProofs.Parser.Layout.CodeScope
