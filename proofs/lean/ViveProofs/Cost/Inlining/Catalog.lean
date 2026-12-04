-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Queue

/-! Retained names are exactly the local declarations reached through the emitted, partially inlined bodies. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining

open Vive.Surface.Export.Retained
open Analysis.Worklist (Run Front)

def Edge (ctx : Context) (entry : String) (named : Bool) (parent : String) (worker : Bool) (n : String) :=
  ∃ d, Retained.frame ctx entry named parent = .ok d ∧ (worker,n) ∈ children d

inductive Follow (ctx : Context) (entry : String) (named : Bool) : String → Prop where
  | root : Follow ctx entry named entry
  | next (from_ : Follow ctx entry named x) (use_ : Edge ctx entry named x w n) (declared : n ∈ ctx.declarations) :
      Follow ctx entry named n

theorem Follow.local_ (hop : Follow ctx entry named n) (found : entry ∈ ctx.declarations) : n ∈ ctx.declarations := by
  cases hop <;> assumption

theorem edge_of (here : Retained.frame ctx entry named parent = .ok d) :
    Edge ctx entry named parent worker n ↔ (worker,n) ∈ children d := by simp [Edge,here]

structure Catalog (ctx : Context) (entry : String) (named : Bool) (work : Queue) : Prop extends Ready work where
  built : ∀ n d, work.2.bodies[n]? = some d → Retained.frame ctx entry named n = .ok d
  roles : ∀ w n, n ∈ role work.2 w ↔ ∃ parent ∈ work.2.bodies, Edge ctx entry named parent w n
  requested : ∀ n, n ∈ work.2.required ↔ n = entry ∨ (n ∈ ctx.declarations ∧ ∃ w, n ∈ role work.2 w)
  traced : ∀ n, n ∈ work.2.required → Follow ctx entry named n

theorem original (ctx : Context) (entry : String) (named : Bool) : Catalog ctx entry named ([entry],seed entry) := by
  refine ⟨ready_seed entry,by simp [seed],?_,?_,?_⟩
  · simp [seed,role]
  · simp [seed,role,eq_comm (a := entry)]
  intro n has
  have h : n = entry := by simpa [seed,eq_comm (a := entry)] using has
  cases h; exact .root

theorem Catalog.front (p : Catalog ctx entry named (n::ns,s)) : Follow ctx entry named n :=
  p.traced n ((p.required n).mpr (.inl List.mem_cons_self))

theorem Catalog.step (p : Catalog ctx entry named (n::ns,s))
    (hit : visit ctx entry named n ns s = .ok more) : Catalog ctx entry named more := by
  have ready := p.toReady.next hit
  obtain ⟨d,ok,rfl⟩ := visited.mp hit
  let now := (arrive ctx (record (ns,s) n d) (children d)).2
  have frame := changes ctx (record (ns,s) n d) (children d)
  have own : now.bodies = s.bodies.insert n d := frame.bodies
  have req : ∀ x, x ∈ now.required ↔ x ∈ s.required ∨ x ∈ ctx.declarations ∧ ∃ w, (w,x) ∈ children d := frame.needed
  have edge : ∀ w x, x ∈ role now w ↔ x ∈ role s w ∨ (w,x) ∈ children d := by
    intro w x
    cases w <;> exact frame.roles _ x
  refine ⟨ready,?_,?_,?_,?_⟩
  · intro x v found
    change now.bodies[x]? = some v at found
    rw [own,Std.HashMap.getElem?_insert] at found
    split at found
    · rename_i same
      cases eq_of_beq same
      cases Option.some.inj found
      exact ok
    exact p.built x v found
  · intro w x
    change x ∈ role now w ↔ ∃ y ∈ now.bodies, Edge ctx entry named y w x
    rw [edge,own,p.roles]
    simp only [Std.HashMap.mem_insert,beq_iff_eq,or_and_right,exists_or,exists_eq_left',edge_of ok,or_comm]
  · intro x
    change x ∈ now.required ↔ x = entry ∨ x ∈ ctx.declarations ∧ ∃ w, x ∈ role now w
    rw [req,p.requested]
    simp only [edge,exists_or,and_or_left,or_assoc]
  intro x need
  rcases (req x).mp need with known | ⟨local_,w,raw⟩
  · exact p.traced x known
  exact p.front.next ⟨d,ok,raw⟩ local_

theorem Catalog.trace (h : Run (visit ctx entry named) xs s hist out)
    (ready : Catalog ctx entry named (xs,s)) (ok : out = .ok frames) : Catalog ctx entry named ([],frames) := by
  induction h with
  | empty => cases Except.ok.inj ok; exact ready
  | failed => contradiction
  | step hit _ ih => exact ih (ready.step hit) ok

theorem complete (ok : discover ctx entry named = .ok out) : Catalog ctx entry named ([],out) := by
  obtain ⟨history,ran⟩ := Analysis.Worklist.ran ok
  exact Catalog.trace ran (original ..) rfl

theorem Catalog.required_iff (h : Catalog ctx entry named ([],frames)) (n : String) :
    n ∈ frames.required ↔ Follow ctx entry named n := by
  refine ⟨h.traced n,fun hop=>?_⟩
  induction hop with
  | root => exact (h.requested _).mpr (.inl rfl)
  | next from_ edge declared ih =>
    have here := (h.toReady.move _).mp ih
    have role_ := (h.roles _ _).mpr ⟨_,here,edge⟩
    exact (h.requested _).mpr (.inr ⟨declared,_,role_⟩)

theorem Catalog.bodies_iff (h : Catalog ctx entry named ([],frames)) (n : String) :
    n ∈ frames.bodies ↔ Follow ctx entry named n := (h.toReady.move n).symm.trans (h.required_iff n)

theorem binding (ok : discover ctx entry named = .ok frames) :
    frames.bodies[n]? = some d ↔ Follow ctx entry named n ∧ Retained.frame ctx entry named n = .ok d := by
  have h := complete ok
  constructor
  · intro got
    have key : n ∈ frames.bodies := by simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,got]
    exact ⟨(h.bodies_iff n).mp key,h.built _ _ got⟩
  rintro ⟨path,row⟩
  obtain ⟨v,hv⟩ : ∃ v, frames.bodies[n]? = some v := by
    have x := (h.bodies_iff n).mpr path
    simpa [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,Option.isSome_iff_exists] using x
  rw [hv,Except.ok.inj ((h.built _ _ hv).symm.trans row)]

theorem roles (ok : discover ctx entry named = .ok frames) (w : Bool) (n : String) :
    n ∈ role frames w ↔ ∃ parent, Follow ctx entry named parent ∧ Edge ctx entry named parent w n := by
  have h := complete ok
  rw [h.roles]
  simp only [h.bodies_iff]

end ViveProofs.Cost.Inlining
