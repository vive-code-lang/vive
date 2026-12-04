-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Discovery

/-! The retained-frame collector marks each demanded local name once and records dispatch and ordinary uses. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining

open Vive.Surface.Export.Retained
open Analysis.Worklist (Run Front)

def role (s : Frames) (worker : Bool) := if worker then s.workers else s.called

structure Change (ctx : Context) (q after_ : Queue) (xs : List (Bool × String)) : Prop where
  bodies : after_.2.bodies = q.2.bodies
  needed : ∀ n, n ∈ after_.2.required ↔ n ∈ q.2.required ∨ n ∈ ctx.declarations ∧ ∃ w, (w,n) ∈ xs
  roles : ∀ w n, n ∈ role after_.2 w ↔ n ∈ role q.2 w ∨ (w,n) ∈ xs

theorem single (ctx : Context) (q : Queue) (pair : Bool × String) :
    Change ctx q (append ctx q pair) [pair] := by
  obtain ⟨w,n⟩ := pair
  obtain ⟨xs,s⟩ := q
  constructor
  · cases w <;> simp only [append,demand,Bool.false_eq_true,if_false,if_true] <;> split <;> rfl
  · intro y
    have role_ : (∃ a, (a,y) ∈ [(w,n)]) ↔ y = n := by simp
    rw [role_]
    simp only [Std.HashMap.mem_iff_contains,Std.HashSet.mem_iff_contains]
    by_cases eq : y = n <;> cases w <;> simp only [append,demand,Bool.false_eq_true,if_false,if_true] <;> split <;>
      simp_all [Std.HashSet.contains_insert,eq_comm (a := n)]
  intro b y
  cases b <;> cases w <;> simp only [append,demand,Bool.false_eq_true,if_false,if_true] <;> split <;>
    simp [role,Std.HashSet.mem_insert,eq_comm (a := n),or_comm]

theorem Change.plus (a : Change ctx q r xs) (b : Change ctx r t ys) : Change ctx q t (xs++ys) := by
  refine ⟨b.bodies.trans a.bodies,fun n=>?_,fun w n=>?_⟩
  · rw [b.needed,a.needed]
    simp only [List.mem_append,exists_or,and_or_left,or_assoc]
  rw [b.roles,a.roles,List.mem_append,or_assoc]

theorem changes (ctx : Context) (q : Queue) (xs : List (Bool × String)) : Change ctx q (arrive ctx q xs) xs := by
  induction xs generalizing q with
  | nil => exact ⟨rfl,by simp [arrive],by simp [arrive]⟩
  | cons x xs ih => exact (single ctx q x).plus (ih _)

/-- At every step the discovered names partition into a duplicate-free
    pending list and the frames that were successfully materialized. -/
structure Ready (q : Queue) : Prop where
  once : q.1.Nodup
  fresh : ∀ n ∈ q.1, n ∉ q.2.bodies
  required : ∀ n, n ∈ q.2.required ↔ n ∈ q.1 ∨ n ∈ q.2.bodies

theorem ready_seed (n : String) : Ready ([n],seed n) := by
  constructor <;> simp [seed,Std.HashSet.mem_insert,eq_comm (a := n)]

theorem Ready.record (h : Ready (n::ns,s)) (d : Declaration) : Ready (record (ns,s) n d) := by
  obtain ⟨unique,fresh,mem⟩ := h
  obtain ⟨no,tail⟩ := List.nodup_cons.mp unique
  refine ⟨tail,fun key has=>?_,fun key=>?_⟩
  · have other : n ≠ key := fun e=>no (e.symm ▸ has)
    have new_ := fresh key (List.mem_cons_of_mem n has)
    simpa [Inlining.record,Std.HashMap.mem_insert,other] using new_
  simpa [Inlining.record,Std.HashMap.mem_insert,eq_comm (a := n),or_assoc,or_left_comm,or_comm] using mem key

private theorem Ready.push (h : Ready (p,s)) (fresh : n ∉ s.required) :
    Ready (n::p,{s with required := s.required.insert n}) := by
  obtain ⟨u,f,r⟩ := h
  have new_ := mt (r n).mpr fresh
  refine ⟨List.nodup_cons.mpr ⟨fun a=>new_ (.inl a),u⟩,fun x hx=>?_,fun key=>?_⟩
  · rcases List.mem_cons.mp hx with rfl | tail
    · exact fun b=>new_ (.inr b)
    exact f x tail
  simp only [Std.HashSet.mem_insert,beq_iff_eq,List.mem_cons,r,or_assoc,eq_comm (a := n)]

theorem Ready.append (h : Ready q) (ctx : Context) (pair : Bool × String) : Ready (append ctx q pair) := by
  obtain ⟨p,s⟩ := q
  obtain ⟨worker,n⟩ := pair
  by_cases add : ctx.declarations.contains n && !s.required.contains n
  · have fresh : n ∉ s.required := by
      simpa [Std.HashSet.mem_iff_contains] using (show ctx.declarations.contains n ∧ ¬s.required.contains n by simpa using add).2
    have pushed := h.push fresh
    cases worker <;> simp only [Inlining.append,demand,Bool.false_eq_true,if_false,if_true,add] <;>
      exact ⟨pushed.once,pushed.fresh,pushed.required⟩
  cases worker <;> simp only [Inlining.append,demand,Bool.false_eq_true,if_false,if_true,add] <;>
    exact ⟨h.once,h.fresh,h.required⟩

theorem Ready.arrive (h : Ready q) (ls : List (Bool × String)) : Ready (arrive ctx q ls) := by
  induction ls generalizing q with
  | nil => exact h
  | cons x xs ih => exact ih (h.append ctx x)

theorem Ready.next (h : Ready (n::xs,s)) (step : visit ctx entry named n xs s = .ok more) : Ready more := by
  obtain ⟨d,_,rfl⟩ := visited.mp step
  exact (h.record d).arrive _

theorem Ready.move {s : Frames} (h : Ready ([],s)) (n : String) : n ∈ s.required ↔ n ∈ s.bodies := by
  simpa using h.required n

end ViveProofs.Cost.Inlining
