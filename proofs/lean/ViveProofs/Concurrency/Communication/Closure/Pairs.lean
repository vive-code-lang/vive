-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Closure.Activation
import ViveProofs.Concurrency.Communication.Closure.Tasks

/-! # A balanced pair of physical turns

    After selecting opposite workers, the handler and its
    closing continuation meet at the same task in two more
    turns. The sender can be either child of the fork. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

namespace Closure
open Authority (Store runtime event)
open Vive.Channel (Queue Side)
open Vive.Runtime.Service (RunOptions)

open Interference (Chain Source)
open Interference.Full (Handler Stock Reached)
open Scheduler (visit)
open Agreement.Closure (pending sender receiver closing)
open Waiting.Network (cursor)

def Meeting (c : Source) (x y : Stock) := ∃ n d, Chain (Edge c) x n d ∧ Chain (Edge c) y n d

variable {c : Source} {s : Fork}

theorem Meeting.symm (h : Meeting c x y) : Meeting c y x := by
  obtain ⟨_,_,a,b⟩ := h
  exact ⟨_,_,b,a⟩

theorem Meeting.same (x : Stock) : Meeting c x x := ⟨0,x,.stop,.stop⟩

private theorem offset (ok : Rejoin (source c) a b w) (start : Reached c (s.place (.active a) (.active b),w))
    (one : source c a w = .ok (u,n)) (two : source c b w = .ok (v,z)) :
    Meeting c (s.place u (.active b),n) (s.place (.active a) v,z) := by
  obtain ⟨x,y,r,⟨end_,last⟩,rfl,eq,rfl,other,ax,ay⟩ := ok one two
  subst n
  have left := Fork.second (reached (Fork.first start one)) two
  have right := Fork.first (reached (Fork.second start two)) other
  exact ⟨2,_,.next left (.next (Fork.first (reached left) ax) .stop),.next right (.next (Fork.first (reached right) ay) .stop)⟩

def Fits (c : Source) (t : Task) (w : World) :=
  ∃ (s : Fork) (a b : Activation), t = s.place (.active a) (.active b) ∧ Rejoin (source c) a b w

theorem Fits.meeting (match_ : Fits c t w) (one : Edge c (t,w) x) (two : Edge c (t,w) y) : Meeting c x y := by
  obtain ⟨s,a,b,rfl,ok⟩ := match_
  obtain ⟨_,_⟩ := x
  obtain ⟨_,_⟩ := y
  obtain ⟨seen,_,_,left⟩ := one
  obtain ⟨_,_,_,right⟩ := two
  rcases Fork.choice left with ⟨_,l,rfl⟩ | ⟨_,l,rfl⟩ <;> rcases Fork.choice right with ⟨_,r,rfl⟩ | ⟨_,r,rfl⟩
  · cases l.symm.trans r; exact Meeting.same _
  · exact offset ok seen l r
  · exact Meeting.symm (offset ok seen r l)
  · cases l.symm.trans r; exact Meeting.same _

private theorem confirms (h : pending p pred (cursor t)) (typed : ∀ {a}, t = .active a → Located p a) :
    ∃ a, t = .active a ∧ a.held.1.1 = [] ∧ pred a.frame.proc a.frame.pc := by
  cases t with
  | active a =>
    obtain ⟨rows,body,_⟩ := typed rfl
    exact ⟨a,rfl,rows,List.all_eq_true.mp h _ (Waiting.Network.listed body)⟩
  | joining => contradiction
  | returned stop => cases stop <;> contradiction

theorem fits (io : c.cfg.channelIO = false) (pair : closing c.graph (cursor t))
    (typed : ∀ {xs a}, Hosted.focus xs t = some a → Located c.graph a) : Fits c t w := by
  cases t with
  | active => contradiction
  | returned stop => cases stop <;> contradiction
  | joining parent site cut l r =>
    have left : ∀ {a}, l = .active a → Located c.graph a := by rintro _ rfl; exact typed (xs := [false]) rfl
    have right : ∀ {a}, r = .active a → Located c.graph a := by rintro _ rfl; exact typed (xs := [true]) rfl
    rcases Bool.or_eq_true_iff.mp pair with ok | ok
    · obtain ⟨ls,rs⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨a,rfl,ar,send_⟩ := confirms ls left
      obtain ⟨b,rfl,br,stop⟩ := confirms rs right
      exact ⟨⟨parent,site,cut,false⟩,a,b,rfl,rejoin io ar br send_ stop⟩
    · obtain ⟨rs,ls⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨a,rfl,ar,send_⟩ := confirms rs right
      obtain ⟨b,rfl,br,stop⟩ := confirms ls left
      exact ⟨⟨parent,site,cut,true⟩,a,b,rfl,rejoin io ar br send_ stop⟩

end Closure

end ViveProofs.Concurrency.Communication
