-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Preserving.Task
import Vive.Core.Reference.Library.TaskGroup.Repeated.Batch

/-! The actual result places the original record at each
    processed index under its own success/error tag. Its
    complementary queue contains the exact untouched prefix. -/
namespace Vive.Core.Reference.Library.TaskGroup.Preserving

open Scheduled.Public (Partition Complete)
open Repeated (batch batch_item batch_size)
open Dialogue (Method)
variable {f : Method p dst} {x : Group.Input} {xs : Array UInt64} {log : List Lane.Event}

abbrev Table := Array (Option (Bool × UInt64))
def pack (r : Bool × UInt64) := Lane.outcome r.1 (job r.2)
def cells (table : Table) := table.map (Option.map pack)
def mask (bad : UInt64) (xs : Array UInt64) (k : Nat) :=
  batch xs.size (fun i => if i < k then none else some (status bad xs[i]!,xs[i]!))

def rest (x : Group.Input) (xs : Array UInt64) (k : Nat) := Value.buffer x.capacity ((xs.extract 0 k).map job)
def taken (bad : UInt64) (xs : Array UInt64) (k : Nat) := Value.indexed (xs.size-k) (cells (mask bad xs k))
def split (x : Group.Input) (bad : UInt64) (xs : Array UInt64) (k : Nat) :=
  x.finish (rest x xs k) (some (taken bad xs k))

private theorem tagged (c : Plan p f.proc) (shape : x.jobs = xs.map job)
    (part : Partition f x flag log final_) (at_ : log[j]? = some e) :
    e.index + j + 1 = xs.size ∧ Group.value e = some (pack (status c.bad xs[e.index]!,xs[e.index]!)) := by
  obtain ⟨idx,job_,run⟩ := part.each j e at_
  rw [shape,Array.size_map] at idx
  have fit : e.index < xs.size := by omega
  rw [shape,Array.getElem?_map,getElem?_pos xs e.index fit] at job_
  rw [←Option.some.inj job_] at run
  have calc_ : Lane.computes f x.policy (job xs[e.index]) {} (status c.bad xs[e.index]) (job xs[e.index]) {} :=
    ⟨_,c.returns _⟩
  obtain ⟨tag,val,_⟩ := Workers.computed (run {}) calc_
  refine ⟨idx,?_⟩
  simp only [Group.value,tag,val,getElem!_pos xs e.index fit,pack]

private theorem occupies (c : Plan p f.proc) (shape : x.jobs = xs.map job)
    (part : Partition f x flag log final_) (eq : k + log.length = xs.size) :
    Group.suffix k log = cells (mask c.bad xs k) := by
  apply Array.ext_getElem?
  intro i
  by_cases inRange : i < xs.size
  · rw [cells,mask,Array.getElem?_map,batch_item _ inRange]
    by_cases low : i < k
    · rw [if_pos low,Group.vacant low]; rfl
    · rw [if_neg low]
      let j := xs.size-1-i
      have fit : j < log.length := by omega
      have row := getElem?_pos log j fit
      obtain ⟨idx,v⟩ := tagged c shape part row
      rw [Group.staged row (by omega),v,show log[j].index = i by omega]
      rfl
  rw [Array.getElem?_eq_none (by rw [Group.suffix_size]; omega),Array.getElem?_eq_none (by simp [cells,mask]; omega)]

theorem Plan.partition (c : Plan p f.proc) (shape : x.jobs = xs.map job) (part : Partition f x flag log final_) :
    Group.returned x log = split x c.bad xs (xs.size-log.length) := by
  have sz : x.jobs.size = xs.size := by rw [shape,Array.size_map]
  have bound := part.size
  unfold Group.returned split rest taken
  simp only [sz]
  rw [occupies c shape part (by omega),show xs.size-(xs.size-log.length) = log.length by omega,shape,Array.map_extract]

end Vive.Core.Reference.Library.TaskGroup.Preserving
