-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Emission.Output

/-! Every token emitted from a logical line uses an authored site.
    A trailing semicolon or opening brace is anchored at its first
    token. The role's index bounds also cover inline match bodies. -/
namespace ViveProofs.Parser.Layout.Emission
open Vive.Surface
open Vive.Surface.Frame.Logical.Layout (Ending)
open Vive.Surface.Frame.Logical.Layout.Line (Form)

private theorem handler_sites (src : Sites p ts.toList) (hit : i+1 < ts.size) : Sites p (recoveryTokens ts i) := by
  have mark := src.item (i:=i) (by omega)
  simp only [recoveryTokens,Sites.append,Sites.cons,Sites.stamp,mark,src.extract,Sites.nil,and_self]

private theorem transfer_sites (src : Sites p ts.toList) (nonempty : 0 < ts.size) : Sites p (transferTokens ts i) := by
  have mark := src.item nonempty
  simp only [transferTokens,Sites.append,Sites.cons,Sites.stamp,mark,src.extract,Sites.nil,and_self]

theorem ordinary_sites (src : Sites p ts.toList) : Sites p (ordinary ts) := by
  simp only [ordinary]
  split
  · rename_i cond
    have n := cond.1.1
    have a := src.item (i:=0) (by omega)
    simp only [Sites.cons,a,src.extract,and_self]
  · exact src

theorem Tokens.sites (h : Tokens ts form out) (fit : Bounded ts form) (src : Sites p ts.toList) (ne : 0 < ts.size) :
    Sites p out.toList := by
  cases form with
  | handler i => rw [show out.toList = _ from h]; exact handler_sites src fit
  | assignment i => exact Conditional.Arms.sites h (src.extract _ _) (src.extract _ _)
  | transfer i => rw [show out.toList = _ from h]; exact transfer_sites src ne
  | plain _ => rw [show out.toList = _ from h]; exact ordinary_sites src

def Anchored (ts : Array Token) : Ending → Prop
  | .complete => True
  | .semi at_ => at_ = ts[0]!.toSite
  | .block t | .binding t => t = ts[0]!

private theorem uses_head (ts : Array Token) (form : Form) : Anchored ts (endOf ts form) := by
  cases form with
  | plain b => cases b <;> simp only [endOf] <;> split <;> simp [Anchored]
  | _ => trivial

theorem Statement.anchored (h : Statement ts deep e) : Anchored ts e.ending := by
  rcases h with ⟨_,_,_,out⟩ | ⟨_,_,_,_,closed⟩
  · rw [out.2]; exact uses_head ts _
  · rw [closed.1]; trivial

theorem Emitted.anchored (h : Emitted ts deep e) : Anchored ts e.ending := by
  rcases h with ⟨_,statement⟩ | ⟨_,_,arm⟩
  · exact statement.anchored
  unfold Arm at arm
  split at arm
  · obtain ⟨_,_,closed⟩ := arm
    rw [closed.1]; trivial
  · rw [arm.2]; rfl

private theorem closed_sites (h : Closed ending tail) (at_ : Anchored ts ending)
    (src : Sites p ts.toList) (ne : 0 < ts.size) : Sites p tail := by
  cases ending <;> simp only [Closed,Anchored] at h at_
  · rw [h]; exact Sites.nil
  · rw [h,at_]; simpa using src.item ne

private theorem enclosed_sites (closed : Enclosed ts i child e)
    (inside : 0 < (ts.extract (i+1) ts.size).size) (src : Sites p ts.toList) (ne : 0 < ts.size)
    (body : Sites p child.tokens.toList) (own : Anchored (ts.extract (i+1) ts.size) child.ending) :
    Sites p e.tokens.toList := by
  obtain ⟨_,tail,last,eq⟩ := closed
  have tailSites := closed_sites last own (src.extract _ _) inside
  have front : Sites p (inlineHead ts i) := by
    unfold inlineHead pattern
    split
    · exact Sites.cons.mpr ⟨src.item ne,src.extract _ _⟩
    · exact src.extract _ _
  rw [eq]
  simp only [Sites.append,Sites.cons,Sites.stamp,src.item ne,front,body,tailSites,Sites.nil,and_self]

theorem Statement.sites (h : Statement ts deep e) (src : Sites p ts.toList) (ne : 0 < ts.size) :
    Sites p e.tokens.toList := by
  rcases h with ⟨_,_,role,out⟩ | ⟨i,_,head,⟨form,role,out⟩,closed⟩
  · exact out.1.sites role.bounded src ne
  · exact enclosed_sites closed head.nonempty src ne
      (out.1.sites role.bounded (src.extract _ _) head.nonempty) (out.2.symm ▸ uses_head _ form)

theorem Emitted.sites (h : Emitted ts deep e) (src : Sites p ts.toList) (ne : 0 < ts.size) :
    Sites p e.tokens.toList := by
  rcases h with ⟨_,statement⟩ | ⟨i,_,arm⟩
  · exact statement.sites src ne
  unfold Arm at arm
  split at arm
  · rename_i bound
    obtain ⟨_,statement,closed⟩ := arm
    have inside : 0 < (ts.extract (i+1) ts.size).size := by simpa using Nat.sub_pos_of_lt bound
    exact enclosed_sites closed inside src ne (statement.sites (src.extract _ _) inside) statement.anchored
  · rw [arm.1]
    exact Sites.cons.mpr ⟨src.item ne,src.extract _ _⟩

end ViveProofs.Parser.Layout.Emission
