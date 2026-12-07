-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Expression
import ViveProofs.Parser.Layout.Conditional.Boundary
import ViveProofs.Parser.Family.Table

/-! Each arm supplies a complete expression. Only the selected path
    requires a word value, including in nested conditionals. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Frame.StaticWord (value eval)
open Frame.Logical.Conditional (boundary)

def input (path : String) (ts : Array Token) (site : Site) : Cursor :=
  {path,tokens:=ts.push (((ts.back?.map Token.toSite).getD site).token "<eof>")}

def Term (s : Cursor) (e : Expr) :=
  ∃ t p, Infix.Form Infix.Operand s p e t ∧ 1 ≤ p ∧ Infix.rank t < 1 ∧ (token t).text = "<eof>"

private theorem term_iff (plain : s.logicalFrame = false) :
    (∃ t, Pass.finish (expression <* expect "<eof>") s = .ok (e,t)) ↔ Term s e := by
  simp only [Family.end_check,Infix.expression_iff plain (m:=1) (by decide) (by decide),Term]
  constructor
  · rintro ⟨_,u,⟨p,h,low,high⟩,end_,_⟩; exact ⟨u,p,h,low,high,end_⟩
  · rintro ⟨u,p,h,low,high,end_⟩; exact ⟨_,u,⟨p,h,low,high⟩,end_,rfl⟩

def Value (path : String) (ts : Array Token) (site : Site) (active : Bool) (v : Int) : Prop :=
  if ts[0]?.any (·.text == "if") then
    ∃ a b, Conditional.First ts ["then"] 1 a ∧ Conditional.First ts ["else"] 1 b ∧
      ∃ (_ : 1 < a ∧ a+1 < b ∧ b+1 < ts.size) (test yes no : Int),
        Value path (ts.extract 1 a) ts[1]!.toSite active test ∧
        Value path (ts.extract (a+1) b) ts[a+1]!.toSite (active && test != 0) yes ∧
        Value path (ts.extract (b+1)) ts[b+1]!.toSite (active && test == 0) no ∧
        v = if test = 0 then no else yes
  else ∃ e, Term (input path ts site) e ∧ if active then Evaluates path e v else v = 0
termination_by ts.size
decreasing_by all_goals simp only [Array.size_extract]; omega

theorem value_iff : value path ts site active = .ok v ↔ Value path ts site active v := by
  rw [value,Value]
  split
  · simp only [←Conditional.boundary_some]
    cases y : boundary ts ["then"] with
    | none => simp [failAt]
    | some a =>
      cases n : boundary ts ["else"] with
      | none => simp [failAt]
      | some b =>
        simp only [Option.some.injEq,exists_and_left,exists_eq_left']
        split
        next valid =>
          simp only [valid,bind_result,pure,Except.pure,Except.ok.injEq,beq_iff_eq,exists_prop,true_and]
          constructor
          · rintro ⟨x,c,y,l,z,r,eq⟩
            exact ⟨x,value_iff.mp c,y,value_iff.mp l,z,value_iff.mp r,eq.symm⟩
          · rintro ⟨x,c,y,l,z,r,eq⟩
            exact ⟨x,value_iff.mpr c,y,value_iff.mpr l,z,value_iff.mpr r,eq.symm⟩
        next bad => simp [bad,failAt]
  · change (Pass.finish (expression <* expect "<eof>") (input path ts site) >>= _) = .ok v ↔ _
    rw [bind_result]
    simp only [Prod.exists,exists_and_right,term_iff (s:=input path ts site) rfl]
    cases active <;> simp only [Bool.false_eq_true,↓reduceIte,pure,Except.pure,Except.ok.injEq,eval_iff]
    simp only [eq_comm]
termination_by ts.size
decreasing_by all_goals simp only [Array.size_extract]; omega

theorem Value.fits (h : Value path ts site active v) : Fits v := by
  rw [Value] at h
  split at h
  · obtain ⟨a,b,_,_,parts,c,_,_,_,yes,no,rfl⟩ := h
    split
    · exact Value.fits no
    · exact Value.fits yes
  · obtain ⟨_,_,term⟩ := h
    split at term
    · exact term.fits
    · rw [term]; unfold Fits; decide
termination_by ts.size
decreasing_by all_goals simp only [Array.size_extract]; omega

end ViveProofs.Parser.Layout.Static
