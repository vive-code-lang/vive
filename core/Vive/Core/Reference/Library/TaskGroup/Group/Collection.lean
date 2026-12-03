-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Run

/-! Read the completed result as a vacant prefix followed by the
    callback journal in original job order. Its occupancy count
    is exactly the number of jobs removed from the queue. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Lane (Event)
variable {x : Input} {xs : List Lane.Event}

def value (e : Lane.Event) := some (Lane.outcome e.ok e.result)
def suffix (kept : Nat) (events : List Lane.Event) := (List.replicate kept none ++ events.reverse.map value).toArray

def returned (x : Input) (events : List Lane.Event) :=
  let kept := x.jobs.size - events.length
  x.finish (.buffer x.capacity (x.jobs.extract 0 kept)) (some (.indexed events.length (suffix kept events)))

theorem suffix_size : (suffix kept xs).size = kept + xs.length := by simp [suffix]

theorem vacant (h : i < kept) : (suffix kept xs)[i]? = some none := by
  simp [suffix,List.getElem?_append,h]

theorem staged (at_ : xs[j]? = some e) (pos : kept+xs.length = i+j+1) : (suffix kept xs)[i]? = some (value e) := by
  have bound := (List.getElem?_eq_some_iff.mp at_).1
  simp only [suffix,List.getElem?_toArray,List.getElem?_append,List.length_replicate,if_neg (show ¬i < kept by omega),
    List.getElem?_map,List.getElem?_reverse' (show i-kept+j+1 = xs.length by omega),at_]
  rfl

theorem packing (h : Lane.History act x.prepared flag xs t d) : results t = suffix t.jobs.size xs := by
  have total := h.count
  change t.jobs.size + xs.length = x.jobs.size at total
  have eq : (results t).size = x.jobs.size := by simp [results,Destination.finish,h.shape.2.2.2,x.initial]
  apply Array.ext_getElem?
  intro i
  by_cases kept : i < t.jobs.size
  · have old := h.space x.space i kept
    rw [vacant kept]
    simp [results,Destination.finish,old]
  by_cases bound : i < x.jobs.size
  · obtain ⟨e,at_,_,_,got⟩ := h.locate (by omega) bound
    change xs[x.jobs.size-1-i]? = some e at at_
    rw [staged at_ (by omega)]
    simp [results,Destination.finish,got,value]
  rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by rw [suffix_size]; omega)]

private def add (n : Nat) (x : Option Value) := if x.isSome then n+1 else n

private theorem noneCount : (List.replicate kept none).foldl add n = n := by
  induction kept with
  | zero => rfl
  | succ _ ih => simpa [List.replicate_succ,add] using ih

private theorem someCount : (xs.map value).foldl add n = n + xs.length := by
  induction xs generalizing n with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons,List.foldl_cons,ih,add,value,Option.isSome_some,if_true,List.length_cons]; omega

theorem suffix_count : count (suffix kept xs) = xs.length := by
  change (suffix kept xs).foldl add 0 = _
  simpa [suffix,noneCount] using (someCount (n := 0) (xs := xs.reverse))

theorem result_eq (h : Lane.History act x.prepared flag xs t d) :
    x.finish t.original (some (published t)) = returned x xs := by
  have total := h.count
  change t.jobs.size + xs.length = x.jobs.size at total
  rw [returned,show x.jobs.size - xs.length = t.jobs.size by omega,published,packing h,suffix_count]
  have same : t.original = Value.buffer x.capacity (x.jobs.extract 0 t.jobs.size) := by
    change Value.buffer t.capacity t.jobs = _
    exact (congrArg (fun cap => Value.buffer cap t.jobs) h.shape.1).trans (congrArg (Value.buffer x.capacity) h.unstarted)
  rw [same]

end Vive.Core.Reference.Library.TaskGroup.Group
