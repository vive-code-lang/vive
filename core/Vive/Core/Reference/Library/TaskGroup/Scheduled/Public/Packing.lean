-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Execute
import Vive.Core.Reference.Library.TaskGroup.Group.Collection

/-! List the completed callbacks in reservation order. Their
    positions in the indexed return reverse this list so
    each value occupies its original input index. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Public

open Interleaving.CallTree (Chain Selection serial select? projectedOracle)
open Interleaving.Hosted (Driver)
open Dialogue (Method)
open Inventory (Scene)
variable {d : Driver σ} {load : σ → Store} {l : Group.Linked source p q}
  {f : Method p dst} {r t : Claim.Request}

open Lane (Event)
open Inventory (Collected)
variable {s : Scene}

structure At (f : Method p dst) (r : Claim.Request) (s : Scene) (k : Nat) (v : Event) : Prop where
  index : v.index+k+1 = r.jobs.size
  job : r.jobs[v.index]? = some v.job
  task : Computed f r.policy v.job v.ok v.result
  output : s.cells[v.index]? = some (.filled (Lane.outcome v.ok v.result))

structure Indexed (f : Method p dst) (r : Claim.Request) (s : Scene) (xs : List Event) : Prop where
  size : s.jobs.size + xs.length = r.jobs.size
  each : ∀ (k : Nat) e, xs[k]? = some e → At f r s k e

private theorem witness (h : Collected f r flag s) (k : Fin (r.jobs.size - s.jobs.size)) : ∃ e, At f r s k.val e := by
  let i := r.jobs.size-1-k.val
  have bound := k.isLt
  have where_ : i+k.val+1 = r.jobs.size := by omega
  have item : r.jobs[i]? = some (r.jobs[i]) := getElem?_pos ..
  obtain ⟨ok,v,slot,work⟩ := h.delivered i _ (by omega) item
  exact ⟨⟨i,_,ok,v⟩,where_,item,work,slot⟩

theorem indexed (h : Collected f r flag s) : ∃ xs, Indexed f r s xs := by
  let read (k : Fin (r.jobs.size-s.jobs.size)) := (witness h k).choose
  have bound := congrArg Array.size h.unstarted
  simp only [Array.size_extract,Nat.sub_zero] at bound
  refine ⟨List.ofFn read,by rw [List.length_ofFn]; omega,?_⟩
  intro k v at_
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp at_
  rw [List.getElem_ofFn]
  exact (witness h ⟨k,by simpa using lt⟩).choose_spec

theorem Indexed.locate (h : Indexed f r s xs) (kept : s.jobs.size ≤ i) (valid : i < r.jobs.size) :
    ∃ e, xs[r.jobs.size-1-i]? = some e ∧ e.index = i ∧ At f r s (r.jobs.size-1-i) e := by
  have total := h.size
  have room : r.jobs.size-1-i < xs.length := by omega
  have here := getElem?_pos xs (r.jobs.size-1-i) room
  have value_ := h.each _ _ here
  have index_ := value_.index
  exact ⟨_,here,by omega,value_⟩

theorem Indexed.packing (h : Indexed f r s xs) (packed : Collected f r flag s) :
    Destination.finish s.cells = Group.suffix s.jobs.size xs := by
  have total := h.size
  have eq : (Destination.finish s.cells).size = r.jobs.size := by simp [Destination.finish,packed.width]
  apply Array.ext_getElem?
  intro i
  by_cases kept : i < s.jobs.size
  · rw [Group.vacant kept]
    simp [Destination.finish,packed.vacant i kept]
  by_cases lt : i < r.jobs.size
  · obtain ⟨e,position,rfl,ran⟩ := h.locate (by omega) lt
    rw [Group.staged position (by omega)]
    simp [Destination.finish,ran.output,Group.value]
  · rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by rw [Group.suffix_size]; omega)]

theorem Indexed.status (h : Indexed f r s xs) (packed : Collected f r flag s) :
    s.flag = true ↔ flag = true ∨ ∃ e ∈ xs, e.ok = false := by
  rw [packed.status]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i,v,where_⟩
    have keep : s.jobs.size ≤ i := by
      by_cases ok : s.jobs.size ≤ i
      · exact ok
      have := packed.vacant i (by omega)
      cases Option.some.inj (this.symm.trans where_)
    have room : i < r.jobs.size := by rw [←packed.width]; exact (Array.getElem?_eq_some_iff.mp where_).1
    obtain ⟨e,position,index_,at_⟩ := h.locate keep room
    refine ⟨e,List.mem_of_getElem? position,?_⟩
    have output := at_.output
    rw [index_,where_] at output
    cases ok : e.ok <;> simp_all [Lane.outcome]
  · rintro ⟨e,member,no⟩
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp member
    exact ⟨e.index,e.result,by simpa [no] using (h.each _ _ hk).output⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Public
