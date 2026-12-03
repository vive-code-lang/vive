-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Order.Plan

namespace ViveProofs.Scheduling.Admission.Order
open Vive.Core Reference

open Machine (Continuation)

private def next (r : Rank) (k : Continuation) :=
  max (level r k.caller.proc k.yes) (level r k.caller.proc k.no)

private def below (r : Rank) : List Continuation → Nat
  | [] => 0
  | k::ks => max (next r k) (below r ks)

private inductive Saved (plan : Plan p watch) : List Continuation → Prop where
  | nil : Saved plan []
  | caller (mem : k.caller.proc ∈ p.procs) (y : k.yes < k.caller.proc.code.size) (n : k.no < k.caller.proc.code.size)
      (arms : level plan.rank k.caller.proc k.yes = 0 ∨ level plan.rank k.caller.proc k.no = 0 ∨
        level plan.rank k.caller.proc k.yes = level plan.rank k.caller.proc k.no)
      (only : next plan.rank k = 0 ∨ below plan.rank ks = 0) (rest : Saved plan ks) : Saved plan (k::ks)

/-- A pending chain belongs to the current procedure or one saved
    caller. Ordinary calls may carry it or leave it with the caller. -/
structure Cursor (plan : Plan p watch) (q : CheckedProc) (pc : Nat) (ks : List Continuation) (limit : Nat) : Prop where
  mem : q ∈ p.procs
  live : pc < q.code.size
  saved : Saved plan ks
  here : activeAt (level plan.rank q pc) limit
  later : activeAt (below plan.rank ks) limit
  single : level plan.rank q pc = 0 ∨ below plan.rank ks = 0

theorem symbol {p : Checked} (found : Machine.findProc p name = .ok q) : q.decl.name = name := by
  simpa using List.find?_some (Interleaving.procedure found)

theorem member (found : Machine.findProc p name = .ok q) : q ∈ p.procs :=
  List.mem_of_find?_eq_some (Interleaving.procedure found)

namespace Cursor
variable {plan : Plan p watch}

theorem entry (found : Machine.findProc p name = .ok q) (max_ : activeAt (plan.rank name 0) n) : Cursor plan q 0 [] n := by
  exact ⟨member found,(plan.valid _ (member found)).1,.nil,by simpa [level,symbol found],Or.inl rfl,.inr rfl⟩

theorem widen (f : Cursor plan q i ks 0) (k : Nat) : Cursor plan q i ks k := by
  obtain ⟨mem,valid,saved,now,later,only⟩ := f
  exact ⟨mem,valid,saved,by unfold activeAt at *; omega,by unfold activeAt at *; omega,only⟩

theorem go (f : Cursor plan q i ks n) (fits : within plan.rank q j (level plan.rank q i)) : Cursor plan q j ks n := by
  obtain ⟨mem,_,saved,bound,rest,only⟩ := f
  obtain ⟨valid,smaller⟩ := fits
  exact ⟨mem,valid,saved,by unfold activeAt at *; omega,rest,by unfold activeAt at *; omega⟩

theorem choose (f : Cursor plan q i ks n) (yes : within plan.rank q y (level plan.rank q i))
    (no : within plan.rank q z (level plan.rank q i)) (b : Bool) : Cursor plan q (if b then y else z) ks n := by
  cases b <;> apply f.go <;> assumption

theorem after (f : Cursor plan q i ks n) (pos : 0 < level plan.rank q i) (fits : within plan.rank q j 0) :
    Cursor plan q j ks 0 := by
  obtain ⟨mem,_,saved,_,_,only⟩ := f
  exact ⟨mem,fits.1,saved,fits.2,by unfold activeAt at *; omega,by unfold activeAt at *; omega⟩

theorem invoke {k : Continuation} (f : Cursor plan q i ks n) (prev : k.caller.proc = q)
    (call : transfers plan.rank q (level plan.rank q i) name k.yes k.no) (found : Machine.findProc p name = .ok dest) :
    Cursor plan dest 0 (k::ks) n := by
  obtain ⟨mem,_,saved,bound,rest,only⟩ := f
  obtain ⟨⟨hy,y⟩,⟨hz,z⟩,size,one⟩ := call
  subst q
  rw [←symbol found] at size one
  change activeAt (level plan.rank dest 0) _ at size
  change level plan.rank dest 0 = 0 ∨ _ at one
  refine ⟨member found,(plan.valid _ (member found)).1,.caller mem hy hz (by unfold activeAt at *; omega) ?_ saved,by unfold activeAt at *; omega,?_,?_⟩
  all_goals simp only [below,next,activeAt] at *; omega

theorem resume {k : Continuation} (f : Cursor plan q i (k::ks) n) (b : Bool) :
    Cursor plan k.caller.proc (if b then k.yes else k.no) ks n := by
  have lim := f.later
  cases f.saved with | caller mem yes no arms only saved =>
  simp only [below,next] at lim only
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> exact ⟨mem,by assumption,saved,by unfold activeAt at *; omega,by unfold activeAt at *; omega,by unfold activeAt at *; omega⟩

end Cursor

abbrev Focus (plan : Plan p watch) (f : Machine.Frame) := Cursor plan f.proc f.pc

inductive Bounded (plan : Plan p watch) : Nat → Scheduler.Task → Prop where
  | active (ok : Focus plan a.frame a.stack n) : Bounded plan n (.active a)
  | joining (rest : ∀ u v, Cursor plan a.frame.proc (site.continuation u v) a.stack 0)
      (left : Bounded plan n l) (right : Bounded plan 0 r) : Bounded plan n (.joining a site cut l r)
  | parked (rest : ∀ u v, Cursor plan a.frame.proc (site.continuation u v) a.stack n)
      (left : Bounded plan 0 l) (right : Bounded plan 0 r) : Bounded plan n (.joining a site cut l r)
  | right (rest : ∀ u v, Cursor plan a.frame.proc (site.continuation u v) a.stack 0)
      (left : Bounded plan 0 l) (right : Bounded plan n r) : Bounded plan n (.joining a site cut l r)
  | done : Bounded plan n (.returned stop hs bs)

end ViveProofs.Scheduling.Admission.Order
