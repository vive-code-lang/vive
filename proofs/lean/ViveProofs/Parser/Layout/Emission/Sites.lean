-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Emission.Output

/-! Every token emitted from a logical line uses an authored site.
    A statement end or scope opener is anchored at its first
    token. The role's index bounds also cover inline match bodies. -/
namespace ViveProofs.Parser.Layout.Emission
open Vive.Surface
open Vive.Surface.Frame.Logical.Layout (Ending armBody)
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
  | transfer i => rw [show out.toList = _ from h]; exact transfer_sites src ne
  | plain _ =>
    rw [show out.toList = placed ts from h]
    unfold placed
    split
    · exact fun t ht => src t (List.mem_filter.mp ht).1
    · exact ordinary_sites src

def Anchored (ts : Array Token) : Ending → Prop
  | .complete => True
  | .semi at_ => at_ = ts[0]!.toSite
  | .block t | .binding t => t = ts[0]!

private theorem uses_head (ts : Array Token) (form : Form) : Anchored ts (endOf ts form) := by
  cases form with
  | plain b => cases b <;> simp only [endOf] <;> first | rfl | split <;> rfl
  | _ => trivial

theorem Statement.anchored (h : Statement ts deep e) : Anchored ts e.ending := by
  rcases h with ⟨_,_,_,out⟩ | ⟨_,_,_,_,closed⟩
  · rw [out.2]; exact uses_head ts _
  · rw [closed.1]; trivial

theorem Emitted.anchored (h : Emitted ts deep kind e) : Anchored ts e.ending := by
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
    {input : Array Token} (inside : 0 < input.size) (parts : Sites p input.toList)
    (src : Sites p ts.toList) (ne : 0 < ts.size)
    (body : Sites p child.tokens.toList) (own : Anchored input child.ending) :
    Sites p e.tokens.toList := by
  obtain ⟨_,tail,last,eq⟩ := closed
  have tailSites := closed_sites last own parts inside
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
  · exact enclosed_sites closed head.nonempty (src.extract _ _) src ne
      (out.1.sites role.bounded (src.extract _ _) head.nonempty) (out.2.symm ▸ uses_head _ form)

theorem Emitted.sites (h : Emitted ts deep kind e) (src : Sites p ts.toList) (ne : 0 < ts.size) :
    Sites p e.tokens.toList := by
  rcases h with ⟨_,statement⟩ | ⟨i,_,arm⟩
  · exact statement.sites src ne
  unfold Arm at arm
  split at arm
  · rename_i bound
    obtain ⟨_,statement,closed⟩ := arm
    have inside : 0 < (ts.extract (i+1) ts.size).size := by simpa using Nat.sub_pos_of_lt bound
    have items := src.extract (i+1) ts.size
    have parts : 0 < (armBody ts i kind).size ∧ Sites p (armBody ts i kind).toList := by
      simp only [armBody]
      split
      · refine ⟨by simp; omega, ?_⟩
        rw [Array.toList_append,Sites.append]
        exact ⟨Sites.cons.mpr ⟨items.item inside,Sites.nil⟩,items⟩
      · exact ⟨inside,items⟩
    exact enclosed_sites closed parts.1 parts.2 src ne (statement.sites parts.2 parts.1) statement.anchored
  · rw [arm.1]
    exact Sites.cons.mpr ⟨src.item ne,src.extract _ _⟩

end ViveProofs.Parser.Layout.Emission
