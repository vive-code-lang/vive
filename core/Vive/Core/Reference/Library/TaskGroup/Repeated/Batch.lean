-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Repeated.Kernel
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Agreement

/-! Any completed task group started with a clear token and
    repeated word jobs returns a full array of the corresponding
    iterates, with an empty queue and the original host store. -/
namespace Vive.Core.Reference.Library.TaskGroup.Repeated

open Group (Input)
open Dialogue (Method)
open Scheduled.Public (Partition Complete)
variable {f : Method p dst} {x : Input} {xs : List Lane.Event}

def batch (n : Nat) (make : Nat → α) := Array.ofFn (fun i : Fin n => make i.val)

@[simp] theorem batch_size (make : Nat → α) : (batch n make).size = n := by simp [batch]
theorem batch_item (make : Nat → α) (h : i < n) : (batch n make)[i]? = some (make i) := by
  rw [getElem?_pos _ _ (by simp [h])]
  simp [batch]

theorem batch_push (f : Nat → α) : (batch n f).push (f n) = batch (n+1) f := by
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_push,batch_size]
  by_cases eq : i = n
  · subst i
    rw [if_pos rfl,batch_item _ (by omega)]
  rw [if_neg eq]
  by_cases lt : i < n
  · rw [batch_item _ lt,batch_item _ (by omega)]
  rw [Array.getElem?_eq_none (by rw [batch_size]; omega),Array.getElem?_eq_none (by rw [batch_size]; omega)]

def sparse (n i : Nat) (f : Nat → α) := batch n (fun k => if k < i then none else some (f k))
theorem cleared (f : Nat → α) : (sparse n i f).set! i none = sparse n (i+1) f := by
  apply Array.ext_getElem?
  intro k
  by_cases fit : k < n
  · rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
    unfold sparse
    simp only [batch_item _ fit,batch_size]
    split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)
  rw [Array.getElem?_eq_none (by simp [sparse]; omega),Array.getElem?_eq_none (by simp [sparse]; omega)]

def oneBased (i : Nat) := (i+1).toUInt64

def results (n : Nat) (make : Nat → Value) := batch n (fun i => some (Lane.outcome true (make i)))
def full (x : Input) (make : Nat → Value) :=
  x.finish (.buffer x.capacity #[]) (some (.indexed x.jobs.size (results x.jobs.size make)))

private theorem ordered (count_ : xs.length = n)
    (output_ : ∀ k e, xs[k]? = some e → e.index+k+1 = n ∧ Group.value e = some (Lane.outcome true (make e.index))) :
    Group.suffix 0 xs = results n make := by
  apply Array.ext_getElem?
  intro i
  by_cases bound : i < n
  · let k := n-1-i
    have fit : k < xs.length := by omega
    have row := getElem?_pos xs k fit
    obtain ⟨idx,val⟩ := output_ k _ row
    have pos : xs[k].index = i := by omega
    rw [Group.staged row (by omega),val,pos,results,batch_item _ bound]
  rw [Array.getElem?_eq_none (by rw [Group.suffix_size]; omega),Array.getElem?_eq_none (by simp [results]; omega)]

theorem completed (live : Group.live x base clones false)
    (jobs : x.jobs = batch n build)
    (one : ∀ i, i < n → Lane.computes f x.policy (build i) {} true (make i) {})
    (seen : Complete f x base clones false slots after) : slots = full x make ∧ after = base := by
  obtain ⟨xs,tag,part,rfl,rfl⟩ := seen
  have size : x.jobs.size = n := by rw [jobs,batch_size]
  have each (k : Nat) (e : Lane.Event) (read : xs[k]? = some e) :
      e.index+k+1 = x.jobs.size ∧ e.ok = true ∧ e.result = make e.index := by
    obtain ⟨idx,found,run⟩ := part.each k e read
    have fit : e.index < n := by omega
    rw [jobs,batch_item _ fit] at found
    obtain ⟨tag,val,_⟩ := Workers.computed (run {}) ((Option.some.inj found) ▸ one e.index fit)
    exact ⟨idx,tag,val⟩
  have clear : tag = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    rcases part.status.mp yes with bound|⟨e,member,failed⟩
    · contradiction
    obtain ⟨k,found⟩ := List.mem_iff_getElem?.mp member
    rw [(each k e found).2.1] at failed
    cases failed
  have all_ := part.all clear
  have sorted := ordered (make := make) all_ (fun k e read => by
    obtain ⟨idx,yes,result⟩ := each k e read
    exact ⟨idx,by rw [Group.value,yes,result]⟩)
  have empty : x.jobs.extract 0 0 = #[] := Array.eq_empty_of_size_eq_zero (by simp)
  constructor
  · simp [Group.returned,full,all_,sorted,empty]
  · rw [clear]; exact live.kept

def Plan.output (s : Plan p q) (seed rounds : Nat → UInt64) (i : Nat) := Value.word (s.answer (seed i) (rounds i))
def items (seed rounds : Nat → UInt64) (i : Nat) := job (seed i) (rounds i)

theorem Plan.group (s : Plan p f.proc) (live : Group.live x base clones false)
    (jobs : x.jobs = batch n (items seed rounds))
    (seen : Complete f x base clones false slots after) :
    slots = full x (s.output seed rounds) ∧ after = base :=
  completed live jobs (fun _ _ => ⟨_,s.returns _ _⟩) seen

end Vive.Core.Reference.Library.TaskGroup.Repeated
