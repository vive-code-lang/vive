-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Endless

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Vive.Compiler.Correspondence.Scheduling (phase)

namespace Order
variable {e : Session σ}
abbrev State (σ : Type) := Scheduler.Task × Scheduler.World × σ
abbrev Schedule := Nat → Nat
variable {schedule : Schedule} {x : State σ}

def segment (schedule : Schedule) (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => schedule i :: segment schedule (i+1) n

@[simp] theorem size : (segment schedule i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simpa only [segment,List.length_cons] using congrArg Nat.succ (ih (i := i+1))

@[simp] theorem same : segment (fun _ => a) i n = List.replicate n a := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [segment,ih,List.replicate_succ]

def Running (e : Session σ) (x : State σ) (b : Bits) (ts : List Nat) :=
  ∃ u z r, e.follows x.1 x.2 b ts u z r ∧ phase u = .live

theorem prefix_ (forever : e.Forever b schedule) (n : Nat) : Running e e.begin_ b (segment schedule 0 n) := by
  obtain ⟨states,votes,first,rfl,go⟩ := forever
  rw [←first]
  suffices h : ∀ i, Running e (states i) (votes i) (segment schedule i n) from h 0
  induction n with
  | zero => exact fun i => ⟨_,_,_,.nil,(go i).1⟩
  | succ _ ih =>
    intro i
    obtain ⟨u,z,r,run,end_⟩ := ih (i+1)
    obtain ⟨_,step_,votes_⟩ := go i
    rw [votes_] at run
    exact ⟨u,z,r,.cons step_ run,end_⟩

def Lasting (e : Session σ) (schedule : Schedule) (i : Nat) (x : State σ) :=
  ∀ k, ∃ n ≥ k, ∃ b, Running e x b (segment schedule i n)

private theorem live (ran : Running e x b ts) : phase x.1 = .live := by
  obtain ⟨u,z,r,path,live_⟩ := ran
  cases t : x.1 <;> try rfl
  rw [t] at path
  rw [(Prod.mk.inj (path.unique idle)).1] at live_
  exact live_

private theorem often {p : Bool → Nat → Prop} (h : ∀ k, ∃ n ≥ k, ∃ b, p b n) :
    ∃ b, ∀ k, ∃ n ≥ k, p b n := by
  by_cases unbounded : ∀ k, ∃ n ≥ k, p true n
  · exact ⟨true,unbounded⟩
  obtain ⟨bound,limited⟩ := Classical.not_forall.mp unbounded
  refine ⟨false,fun k => ?_⟩
  obtain ⟨n,ge,v,hit⟩ := h (max k bound)
  cases v
  · exact ⟨n,by omega,hit⟩
  · exact (limited ⟨n,by omega,hit⟩).elim

private theorem next_ (many : Lasting e schedule i x) :
    ∃ b y, e.step (schedule i) x.2 x.1 (fun _ => b) = .ok y ∧ Lasting e schedule (i+1) y := by
  let good (v : Bool) (n : Nat) := ∃ y, e.step (schedule i) x.2 x.1 (fun _ => v) = .ok y ∧
    ∃ b, Running e y b (segment schedule (i+1) n)
  have found : ∀ k, ∃ n ≥ k, ∃ b, good b n := by
    intro k
    obtain ⟨n,ge,b,u,z,r,path,on⟩ := many (k+1)
    cases n with
    | zero => omega
    | succ n =>
      cases path with
      | cons step_ rest => exact ⟨n,by omega,b 0,_,step_,_,_,_,_,rest,on⟩
  obtain ⟨b,any⟩ := often found
  obtain ⟨_,_,y,step_,_⟩ := any 0
  refine ⟨b,y,step_,fun k => ?_⟩
  obtain ⟨n,le,_,again,ok⟩ := any k
  cases step_.symm.trans again
  exact ⟨n,le,ok⟩

theorem lasting (h : Lasting e schedule 0 e.begin_) : ∃ b, e.Forever b schedule := by
  let P := fun i => {x // Lasting e schedule i x}
  have move (i) (x : P i) : ∃ y : P (i+1), ∃ flag : Bool, e.step (schedule i) x.val.2 x.val.1 (fun _ => flag) = .ok y.val := by
    obtain ⟨b,y,go,more⟩ := next_ x.property
    exact ⟨⟨y,more⟩,b,go⟩
  let history : (i : Nat) → P i := Nat.rec ⟨e.begin_,h⟩ (fun i x => (move i x).choose)
  let path := fun i => (history i).val
  let ask := fun i => asked (schedule i) (path i).1
  let reply := fun i => (move i (history i)).choose_spec.choose
  obtain ⟨bits,uses⟩ := Bits.schedule ask reply
  refine ⟨bits 0,path,bits,rfl,rfl,fun i => ⟨?_,?_,(uses i).2⟩⟩
  · obtain ⟨_,_,_,ran⟩ := (history i).property 0
    exact live ran
  · have one : e.step (schedule i) (path i).2 (path i).1 (fun _ => reply i) = .ok (path (i+1)) :=
      (move i (history i)).choose_spec.choose_spec
    refine (select_iff ?_).trans one
    intro a loc on
    exact (uses i).1 (by simp [ask,asked,loc,on])

/-- Binary branching compactness. Arbitrarily long live
    prefixes on one prescribed worker order admit a single
    infinite execution with a consistent grant stream. -/
theorem compact : (∃ b, e.Forever b schedule) ↔ ∀ n, ∃ b, Running e e.begin_ b (segment schedule 0 n) :=
  ⟨fun ⟨_,forever⟩ n => ⟨_,prefix_ forever n⟩,fun all => lasting (fun k => ⟨k,Nat.le_refl _,all k⟩)⟩

end Order

end ViveProofs.Scheduling.Admission.Dynamic
