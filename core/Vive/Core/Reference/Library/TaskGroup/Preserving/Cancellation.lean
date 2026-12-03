-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Preserving.Split

/-! The final flag is determined entirely by the initial
    signal and original record values. A newly signalled
    return includes a matching error in its processed suffix. -/
namespace Vive.Core.Reference.Library.TaskGroup.Preserving

open Scheduled.Public (Partition Failing Complete)
open Dialogue (Method)
variable {f : Method p dst} {x : Group.Input} {xs : Array UInt64} {log : List Lane.Event}

def stopped (bad : UInt64) (xs : Array UInt64) (flag : Bool) := flag || decide (bad ∈ xs)

structure Portion (bad : UInt64) (xs : Array UInt64) (flag : Bool) (kept : Nat) : Prop where
  size : kept ≤ xs.size
  idle : flag = true → kept = xs.size
  all : stopped bad xs flag = false → kept = 0
  witnessed : flag = false → bad ∈ xs → ∃ i, kept ≤ i ∧ xs[i]? = some bad

private theorem failure (s : Plan p f.proc) (shape : x.jobs = xs.map job) : Failing f x ↔ s.bad ∈ xs := by
  constructor
  · rintro ⟨i,item,m,v,n,found,ran⟩
    rw [shape,Array.getElem?_map] at found
    obtain ⟨u,at_,rfl⟩ := Option.map_eq_some.mp found
    have ref_ : Lane.computes f x.policy (job u) m (status s.bad u) (job u) m := ⟨_,s.returns u⟩
    have eq : u = s.bad := by simpa [status] using (Workers.computed ref_ ran).1
    exact Array.mem_iff_getElem?.mpr ⟨i,eq ▸ at_⟩
  · intro hit
    obtain ⟨i,found⟩ := Array.mem_iff_getElem?.mp hit
    have ref_ : Lane.computes f x.policy (job s.bad) {} (status s.bad s.bad) (job s.bad) {} := ⟨_,s.returns _⟩
    simp [status] at ref_
    exact ⟨i,_,{},_,{},by simp [shape,Array.getElem?_map,found],ref_⟩

theorem Plan.stopped (s : Plan p f.proc) (shape : x.jobs = xs.map job) (part : Partition f x flag log final_) :
    final_ = Preserving.stopped s.bad xs flag := by
  apply Bool.eq_iff_iff.mpr
  simp only [Preserving.stopped,Bool.or_eq_true,decide_eq_true_eq,part.cancelled,failure s shape]

theorem Plan.portion (s : Plan p f.proc) (shape : x.jobs = xs.map job) (part : Partition f x flag log final_) :
    Portion s.bad xs flag (xs.size-log.length) := by
  have sz : x.jobs.size = xs.size := by rw [shape,Array.size_map]
  refine ⟨by omega,fun h => by rw [part.idle h]; simp,?_,?_⟩
  · intro done_
    rw [part.all ((s.stopped shape part).trans done_),sz,Nat.sub_self]
  · intro clear fail
    have on : final_ = true := part.cancelled.mpr (.inr ((failure s shape).mpr fail))
    obtain ⟨e,member,err⟩ := (part.status.mp on).resolve_left (by simp [clear])
    obtain ⟨i,v⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨idx,found,ran⟩ := part.each i e v
    have lim := (List.getElem?_eq_some_iff.mp v).1
    rw [shape,Array.getElem?_map] at found
    obtain ⟨u,at_,eq⟩ := Option.map_eq_some.mp found
    have work : Lane.computes f x.policy (job u) {} (status s.bad u) (job u) {} := ⟨_,s.returns _⟩
    rw [←eq,err] at ran
    have bad : u = s.bad := by simpa [status] using (Workers.computed work (ran {})).1
    exact ⟨e.index,by omega,bad ▸ at_⟩

theorem Plan.group (s : Plan p f.proc) (shape : x.jobs = xs.map job)
    (got : Complete f x base clones flag slots after) :
    ∃ kept, Portion s.bad xs flag kept ∧ slots = split x s.bad xs kept ∧
      after = Group.signaled x base clones (Preserving.stopped s.bad xs flag) := by
  obtain ⟨_,_,part,rfl,rfl⟩ := got
  exact ⟨_,s.portion shape part,s.partition shape part,congrArg _ (s.stopped shape part)⟩

end Vive.Core.Reference.Library.TaskGroup.Preserving
