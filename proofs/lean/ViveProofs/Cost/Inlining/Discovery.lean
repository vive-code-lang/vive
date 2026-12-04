-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Export.Retained
import Vive.Analysis.Unseen
import Vive.Core.Result

/-! The emitter’s worklist consumes one unit of remaining capacity on each visit, including refusals. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining

open Vive.Surface.Export.Retained
open Analysis (unseen)

def remaining (ctx : Context) (w : Queue) :=
  (unseen ctx.declarations.keys w.2.required).length + w.1.length

def links (ln : Line) :=
  let op := (Source.statement ln.words).2
  (Source.Targets.names op).map (fun n => (["parallel","fork"].contains (op.headD ""),n))

def children (d : Declaration) := d.body.toList.flatMap links
def append (ctx : Context) (w : Queue) (link : Bool × String) := demand ctx link.1 w link.2
def arrive (ctx : Context) (w : Queue) (ls : List (Bool × String)) := ls.foldl (append ctx) w

theorem gathered (ctx : Context) (q : Queue) (d : Declaration) :
    d.body.foldl (collect ctx) q = arrive ctx q (children d) := by
  unfold arrive children
  rw [←Array.foldl_toList]
  generalize d.body.toList = lines
  induction lines generalizing q with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,List.flatMap_cons,List.foldl_append,ih,links,List.foldl_map,append,collect]

theorem decreased (ctx : Context) (q : Queue) (link : Bool × String) :
    remaining ctx (append ctx q link) ≤ remaining ctx q := by
  obtain ⟨w,n⟩ := link
  obtain ⟨p,s⟩ := q
  by_cases h : ctx.declarations.contains n && !s.required.contains n
  · have both : ctx.declarations.contains n ∧ ¬s.required.contains n := by simpa using h
    have key : n ∈ ctx.declarations.keys :=
      Std.HashMap.mem_keys.mpr (Std.HashMap.mem_iff_contains.mpr both.1)
    have new_ : ¬s.required.contains n := both.2
    have lt := Analysis.unseen_insert_lt key new_
    cases w <;> simp only [append,demand,Bool.false_eq_true,if_true,if_false,h,remaining,List.length_cons] <;> omega
  cases w <;> simp only [append,demand,Bool.false_eq_true,if_true,if_false,h,remaining] <;> exact Nat.le_refl _

theorem payable (ls : List (Bool × String)) (q : Queue) :
    remaining ctx (arrive ctx q ls) ≤ remaining ctx q := by
  induction ls generalizing q with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (ih _) (decreased ctx q x)

def record (q : Queue) (n : String) (d : Declaration) : Queue :=
  (q.1,{q.2 with bodies := q.2.bodies.insert n d})

theorem visited : visit ctx entry named name p s = .ok out ↔
    ∃ d, Retained.frame ctx entry named name = .ok d ∧ out = arrive ctx (record (p,s) name d) (children d) := by
  unfold visit
  constructor
  · intro ok
    obtain ⟨d,h,made⟩ := Core.Result.bind_ok ok
    exact ⟨d,h,(Except.ok.inj made).symm.trans (gathered ..)⟩
  rintro ⟨d,ok,rfl⟩
  simp only [ok,bind,Except.bind,pure,Except.pure,gathered,record]

theorem spends (ok : visit ctx entry named name p s = .ok out) :
    remaining ctx out < remaining ctx (name::p,s) := by
  obtain ⟨_,_,rfl⟩ := visited.mp ok
  exact Nat.lt_of_le_of_lt (payable ..) (by simp [remaining,record])

open Analysis.Worklist (Run run)

theorem bounded (ctx : Context) (q : Queue) (entry : String) (named : Bool) :
    ∃ trace, Run (visit ctx entry named) q.1 q.2 trace (run q.1 q.2 (visit ctx entry named)) ∧
      trace.length ≤ remaining ctx q := by
  generalize e : remaining ctx q = k
  induction k using Nat.strongRecOn generalizing q with
  | ind k ih =>
    obtain ⟨p,s⟩ := q
    cases p with
    | nil =>
      have done_ := Run.empty (state := s) (visit := visit ctx entry named)
      exact ⟨_,done_.result.symm ▸ done_,Nat.zero_le _⟩
    | cons n ns =>
      cases hf : visit ctx entry named n ns s with
      | error err =>
        have fail := Run.failed hf
        exact ⟨_,fail.result.symm ▸ fail,by simp [←e,remaining]; omega⟩
      | ok next =>
        obtain ⟨more,state⟩ := next
        have lt := spends hf
        rw [e] at lt
        obtain ⟨trace,tail,size⟩ := ih _ lt _ rfl
        have done_ := Run.step hf tail
        exact ⟨_,done_.result.symm ▸ done_,by simp only [List.length_cons]; omega⟩

theorem initial_budget (found : entry ∈ ctx.declarations) :
    remaining ctx ([entry],seed entry) ≤ ctx.declarations.size := by
  have lt := Analysis.unseen_insert_lt (Std.HashMap.mem_keys.mpr found) (seen := {}) (by simp)
  have le_ : (unseen ctx.declarations.keys ({} : Std.HashSet String)).length ≤ ctx.declarations.size := by
    rw [←Std.HashMap.length_keys]
    exact List.length_filter_le ..
  simp only [remaining,seed,List.length_cons,List.length_nil]
  omega

/-- The emitter rebuilds at most one frame per declaration, including
    the final attempt on the first failure. Its pending list fits the
    same input-sized capacity. -/
theorem discovery (ctx : Context) (entry : String) (named : Bool) (found : entry ∈ ctx.declarations) :
    ∃ trace, Run (visit ctx entry named) [entry] (seed entry) trace (discover ctx entry named) ∧
      trace.length ≤ ctx.declarations.size := by
  obtain ⟨trace,h,len⟩ := bounded ctx ([entry],seed entry) entry named
  exact ⟨trace,h,Nat.le_trans len (initial_budget found)⟩

theorem frontier (path : Run (visit ctx entry named) pending s history out)
    (front : Analysis.Worklist.Front String Frames) (member : front ∈ history) :
    remaining ctx (front.input :: front.rest,front.state) ≤ remaining ctx (pending,s) := by
  induction path with
  | empty => contradiction
  | failed _ => cases List.mem_singleton.mp member; exact Nat.le_refl _
  | step ok _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact Nat.le_refl _
    exact Nat.le_trans (ih later) (Nat.le_of_lt (spends ok))

theorem pending (found : entry ∈ ctx.declarations)
    (path : Run (visit ctx entry named) [entry] (seed entry) history out)
    (member : front ∈ history) : front.rest.length + 1 ≤ ctx.declarations.size := by
  have le_ := Nat.le_trans (frontier path front member) (initial_budget found)
  simp only [remaining,List.length_cons] at le_
  omega

end ViveProofs.Cost.Inlining
