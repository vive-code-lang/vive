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

open Frame.Dimension (compute)

private theorem joined : compute length? (.binary op a b) =
    compute.applyOp op (compute length? a) (compute length? b) :=
  Infix.expression (compute length?) (fun t _ _ => compute.applyOp t)
    (fun _ _ _ => by rw [compute]) op a b

private theorem supported (s : String) :
    (IntegerOp.parse? s).any (fun f => f matches .add | .sub | .mul | .div | .rem) = true ↔
      s ∈ ["+", "-", "*", "/", "%"] := by
  unfold IntegerOp.parse?
  split <;> try simp_all
  unfold IntegerOp.shift?
  split <;> simp_all

private theorem sound (hit : compute length? e = .ok w) : Constant length? e w := by
  cases e
  case literal t n =>
    rw [compute] at hit
    cases Except.ok.inj hit
    exact .literal
  case field base f =>
    simp [compute] at hit
    split at hit <;> try contradiction
    rename_i key
    split at hit <;> try contradiction
    rename_i t path
    split at hit <;> try contradiction
    rename_i n assigned
    cases Except.ok.inj hit
    exact .length key path assigned
  case binary op x y =>
    rw [joined] at hit
    unfold compute.applyOp at hit
    split at hit <;> try contradiction
    rename_i l r left right
    dsimp only at hit
    split at hit <;> try contradiction
    rename_i allowed
    change (IntegerConstant.evaluate "" op l r false).mapError _ = .ok w at hit
    cases value : IntegerConstant.evaluate "" op l r false <;> simp [Except.mapError,value] at hit
    subst w
    exact .binary ((supported _).mp allowed) (sound left) (sound right) value
  all_goals simp [compute] at hit
termination_by sizeOf e

theorem computed_ok_iff : compute length? e = .ok w ↔ Constant length? e w := by
  refine ⟨sound,?_⟩
  intro c
  induction c with
  | literal => rw [compute]
  | length key path len => simp [compute,key,path,len]; rfl
  | binary op _ _ result left right =>
    rw [joined,left,right,compute.applyOp]
    split
    · unfold IntegerConstant.evaluate at result
      simp [result,Except.mapError]
    · rename_i miss
      exact False.elim (miss ((supported _).mpr op))

theorem computed_iff : Frame.Dimension.fold length? e = some w ↔ Constant length? e w := by
  rw [Frame.Dimension.fold,←computed_ok_iff]
  cases compute length? e <;> simp [Except.toOption]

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
