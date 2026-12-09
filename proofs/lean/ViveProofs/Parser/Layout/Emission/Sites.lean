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
    have n := cond.1
    have a := src.item (i:=0) (by omega)
    have b := src.item (i:=operatorIndex ts) (by omega)
    have c := src.item (i:=operatorIndex ts+1) (by omega)
    have last := src.last (by omega)
    simp only [Sites.append,Sites.cons,Sites.stamp,a,b,c,last,src.extract,Sites.nil,and_self]
  · exact src

theorem Tokens.sites (h : Tokens ts form out) (fit : Bounded ts form) (src : Sites p ts.toList) (ne : 0 < ts.size) :
    Sites p out.toList := by
  cases form with
  | handler i => rw [show out.toList = _ from h]; exact handler_sites src fit
  | assignment i => exact Conditional.Arms.sites h (src.extract _ _) (src.extract _ _)
  | result =>
    have start := src.item ne
    exact Conditional.Arms.sites h src (by simp [start])
  | transfer i => rw [show out.toList = _ from h]; exact transfer_sites src ne
  | alternatives i keys => rw [show out.toList = _ from h]; exact ByteMatch.sites fit src
  | arm i opens =>
    cases opens
    · exact MatchArm.sites h fit src
    · rw [show out.toList = _ from h]; exact pattern_sites src ne
  | plain _ => rw [show out.toList = _ from h]; exact ordinary_sites src

def Anchored (ts : Array Token) : Ending → Prop
  | .complete => True
  | .semi at_ => at_ = ts[0]!.toSite
  | .block t | .binding t => t = ts[0]!

private theorem uses_head (ts : Array Token) (form : Form) : Anchored ts (endOf ts form) := by
  cases form with
  | arm _ b => cases b <;> simp [endOf,Anchored]
  | plain b => cases b <;> simp only [endOf] <;> split <;> simp [Anchored]
  | _ => trivial

theorem Emitted.anchored (h : Emitted ts deep e) : Anchored ts e.ending := by
  rcases h with ⟨_,_,_,out⟩ | ⟨_,_,_,_,closed⟩
  · rw [out.2]; exact uses_head ts _
  · rw [closed.1]; trivial

private theorem closed_sites (h : Closed ending tail) (at_ : Anchored ts ending)
    (src : Sites p ts.toList) (ne : 0 < ts.size) : Sites p tail := by
  cases ending <;> simp only [Closed,Anchored] at h at_
  · rw [h]; exact Sites.nil
  · rw [h,at_]; simpa using src.item ne

theorem Emitted.sites (h : Emitted ts deep e) (src : Sites p ts.toList) (ne : 0 < ts.size) :
    Sites p e.tokens.toList := by
  rcases h with ⟨_,_,role,out⟩ | ⟨i,child,head,⟨form,role,out⟩,_,tail,last,eq⟩
  · exact out.1.sites role.bounded src ne
  · have body := src.extract (i+1) ts.size
    have bodySites := out.1.sites role.bounded body head.nonempty
    rw [out.2] at last
    have tailSites := closed_sites last (uses_head _ form) body head.nonempty
    rw [eq]
    simp only [Sites.append,Sites.cons,Sites.stamp,src.item ne,src.extract,bodySites,tailSites,Sites.nil,and_self]

end ViveProofs.Parser.Layout.Emission
