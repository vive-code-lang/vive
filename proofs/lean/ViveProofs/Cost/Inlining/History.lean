-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Catalog

/-! The traversal visits each retained name exactly once, or stops on its first failing rebuild. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining

open Vive.Surface.Export.Retained
open Analysis.Worklist (Run Front)

abbrev Trace := List (Front String Frames)
def order (xs : Trace) := xs.map Front.input

def Supported (ctx : Context) (entry : String) (named : Bool) (n : String) :=
  ∃ d, Retained.frame ctx entry named n = .ok d

def Rejected (ctx : Context) (entry : String) (named : Bool) (attempts : List String) (why : String) :=
  ∃ prior n, attempts = prior ++ [n] ∧
    (∀ name ∈ prior, Supported ctx entry named name) ∧ Retained.frame ctx entry named n = .error why

def Outcome (ctx : Context) (entry : String) (named : Bool) (init : Frames) (attempts : List String) :
    Except String Frames → Prop
  | .ok out => ∀ n, n ∈ out.bodies ↔ n ∈ init.bodies ∨ n ∈ attempts
  | .error why => Rejected ctx entry named attempts why

theorem failure (bad : visit ctx entry named n ns s = .error why) : Retained.frame ctx entry named n = .error why := by
  unfold visit at bad
  cases e : Retained.frame ctx entry named n <;> simp [e,bind,Except.bind,pure,Except.pure] at bad
  rw [bad]

theorem added (hit : visit ctx entry named n ns s = .ok (rest,t)) :
    ∃ d, Retained.frame ctx entry named n = .ok d ∧ t.bodies = s.bodies.insert n d := by
  obtain ⟨d,good,e⟩ := visited.mp hit
  have own := (changes ctx (record (ns,s) n d) (children d)).bodies
  rw [←e] at own
  exact ⟨d,good,own⟩

private theorem Outcome.insert (here : Retained.frame ctx entry named n = .ok d)
    (eq : t.bodies = s.bodies.insert n d) (tail : Outcome ctx entry named t xs out) :
    Outcome ctx entry named s (n::xs) out := by
  cases out with
  | ok f =>
    intro y
    rw [tail y,eq]
    simp [Std.HashMap.mem_insert,eq_comm (a := n),or_comm,or_left_comm,or_assoc]
  | error why =>
    obtain ⟨prior,name,all,before,final_⟩ := tail
    refine ⟨n::prior,name,by rw [all,List.cons_append],?_,final_⟩
    exact List.forall_mem_cons.mpr ⟨⟨d,here⟩,before⟩

theorem history (h : Run (visit ctx entry named) p s rows out) (start : Catalog ctx entry named (p,s)) :
    (order rows).Nodup ∧
      (∀ x ∈ order rows, x ∉ s.bodies ∧ Follow ctx entry named x) ∧ Outcome ctx entry named s (order rows) out := by
  induction h with
  | empty => simp [order,Outcome]
  | failed bad =>
    refine ⟨by simp [order],?_,[],_,rfl,by simp,failure bad⟩
    simp only [order,List.map_cons,List.map_nil,List.mem_singleton]
    exact fun x eq=>eq.symm ▸ ⟨start.fresh _ List.mem_cons_self,start.front⟩
  | @step n ns s rest t rows out hit more ih =>
    obtain ⟨once,seen,ended⟩ := ih (start.step hit)
    obtain ⟨d,here,eq⟩ := added hit
    have fresh : n ∉ order rows := fun k=>(seen n k).1 (by simp [eq])
    refine ⟨List.nodup_cons.mpr ⟨fresh,once⟩,?_,ended.insert here eq⟩
    intro x has
    rcases List.mem_cons.mp has with rfl | known
    · exact ⟨start.fresh _ List.mem_cons_self,start.front⟩
    obtain ⟨absent,path⟩ := seen x known
    exact ⟨fun mem=>absent (by rw [eq,Std.HashMap.mem_insert]; exact Or.inr mem),path⟩

theorem attempts (run : Run (visit ctx entry named) [entry] (seed entry) hist out) :
    (order hist).Nodup ∧ (∀ n ∈ order hist, Follow ctx entry named n) ∧
    match out with
    | .ok _ => ∀ n, n ∈ order hist ↔ Follow ctx entry named n
    | .error why => Rejected ctx entry named (order hist) why := by
  obtain ⟨once,hop,stop⟩ := history run (original ..)
  refine ⟨once,fun n h=>(hop n h).2,?_⟩
  cases out with
  | error _ => exact stop
  | ok frames =>
    intro n
    have used := (complete run.result).bodies_iff n
    rw [stop n] at used
    simpa [seed] using used

/-- Every required materialization succeeds exactly when discovery succeeds.
    In particular, an error in an unreachable body can be ignored. -/
theorem ready_iff (found : entry ∈ ctx.declarations) :
    (∃ frames, discover ctx entry named = .ok frames) ↔
      ∀ n, Follow ctx entry named n → Supported ctx entry named n := by
  constructor
  · rintro ⟨frames,ok⟩ n need
    have h := complete ok
    have key := (h.bodies_iff n).mpr need
    exact ⟨frames.bodies[n],h.built n _ Std.HashMap.getElem?_eq_some_getElem⟩
  intro valid
  cases e : discover ctx entry named with
  | ok frames => exact ⟨_,rfl⟩
  | error err =>
    obtain ⟨rows,h,_⟩ := discovery _ _ named found
    rw [e] at h
    obtain ⟨_,hop,prior,n,all,_,last⟩ := attempts h
    obtain ⟨_,yes⟩ := valid n (hop n (by simp [all]))
    rw [last] at yes; contradiction

end ViveProofs.Cost.Inlining
