-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Ballots.Operation
import ViveProofs.Scheduling.Admission.Dynamic.External.Isolation

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Ballots
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open Interference (Action Crosses Commute Flexible Independent Chain Normal)
open Confluence (Thread Job)
variable {poll : Poller σ} {e : Session σ}

variable {a c : Thread} {b : Bool}

private theorem plain : mode policy f (fixed true) = policy := by
  unfold mode
  split <;> simp [fixed]

private theorem whole {x : State} : action p cfg policy a (m,fixed true) = .ok (u,x) ↔
    Interference.advance p cfg policy a m = .ok (u,x.1) ∧ x.2 = fixed true := by
  rw [action,plain]
  obtain ⟨z,r⟩ := x
  cases Interference.advance p cfg policy a m <;> simp [Except.map,consume,Prod.ext_iff,and_assoc,eq_comm]

private theorem same_stream (h : Commute (Interference.advance p cfg policy) a c m) :
    Commute (action p cfg policy) a c (m,fixed true) := by
  rintro u v ⟨n,r⟩ ⟨z,r'⟩ l k
  obtain ⟨x,eq⟩ := whole.mp l
  obtain ⟨y,other⟩ := whole.mp k
  change r = fixed true at eq
  change r' = fixed true at other
  subst r
  subst r'
  obtain ⟨w,one,two⟩ := h x y
  exact ⟨(w,fixed true),whole.mpr ⟨one,rfl⟩,whole.mpr ⟨two,rfl⟩⟩

private theorem passive (quiet : request a.frame = false) :
    operation p cfg policy poll b a x = operation p cfg policy poll true a x := by
  unfold operation Engine.action
  simp only [Engine.ask,voting]
  cases Provider.Replay.request? p a.frame <;> simp [Engine.choose,mode,Engine.after,quiet]

private theorem charged {z : Memory × σ} (on : request a.frame) (go : operation p cfg policy poll b a x = .ok (u,z)) :
    z = x ∧ ∀ y, operation p cfg policy poll b a y = .ok (u,y) := by
  obtain ⟨_,_,point,_⟩ := gate on
  unfold operation Engine.action at go ⊢
  simp only [Engine.ordinary point,Interference.advance,point,Engine.after,on,↓reduceIte] at go ⊢
  simp only [Engine.choose,voting,id_eq] at go ⊢
  cases result_ : Confluence.fork p (mode policy a.frame (fixed b)) a _ <;> simp only [result_,Except.map] at go ⊢
  · contradiction
  cases go
  exact ⟨rfl,fun _ => rfl⟩

private theorem variable_choice (h : Commute (operation p cfg policy poll true) a c x) :
    Crosses (operation p cfg policy poll b) (operation p cfg policy poll bit) a c x := by
  intro u v n z l r
  cases left_ : request a.frame
  · cases right_ : request c.frame
    · rw [passive left_] at l
      rw [passive right_] at r
      obtain ⟨w,one,two⟩ := h l r
      exact ⟨w,(passive right_).trans one,(passive left_).trans two⟩
    · obtain ⟨rfl,any_⟩ := charged right_ r
      exact ⟨_,any_ n,l⟩
  · obtain ⟨rfl,any_⟩ := charged left_ l
    exact ⟨_,r,any_ z⟩

theorem choices (layout : Arranged p poll) (tree : Hosted.Visits src p names policy q args t)
    (basic : Independent (Interference.advance p cfg policy) m (job t)) :
    Flexible (operation p cfg policy poll) (m,h) (job t) := by
  have base := layout.stable_ (host := h) tree (basic.translate (fun _ _ step => same_stream step))
  exact base.widen (fun _ _ r _ _ => variable_choice (erase (m := (m,h)) r))

end ViveProofs.Scheduling.Admission.Dynamic.External.Ballots
