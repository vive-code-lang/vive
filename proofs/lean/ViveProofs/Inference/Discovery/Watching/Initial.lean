-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Watching.Tracking

/-! The initial worklist has a subscription entry for every
    unresolved original representative. Taking the next
    body keeps the other dependencies available. -/

namespace ViveProofs.Inference.Discovery.Watching

open Vive.Surface Vive.Surface.Elaboration
open Unification

open PrivateInputs (Watch Agenda Snapshot Data initial)

private def register (item : Variable × Nat) (w : Watch) : Id (ForInStep Watch) :=
  if item.1.type.isNone then .yield (w.insert item.2 {}) else .yield w

private theorem registered (xs : List (Variable × Nat)) (w : Watch) (k : Nat)
    (has : w[k]? = some {} ∨ ∃ v, (v,k) ∈ xs ∧ v.type = none) :
    (Id.run (forIn xs w register))[k]? = some {} := by
  induction xs generalizing w with
  | nil => simpa using has
  | cons x xs ih =>
    obtain ⟨v,i⟩ := x
    have cond : w[k]? = some {} ∨ (k = i ∧ v.type = none) ∨ ∃ v, (v,k) ∈ xs ∧ v.type = none := by
      simpa [or_and_right,exists_or,and_assoc] using has
    rw [List.forIn_cons]
    have step : register (v,i) w = .yield (if v.type.isNone then w.insert i {} else w) := by
      unfold register; split <;> rfl
    rw [step]
    apply ih
    by_cases write : v.type = none
    · by_cases addr : i = k
      · simp [write,addr]
      · simpa [write,Std.HashMap.getElem?_insert,addr,Ne.symm addr] using cond
    · simpa [write] using cond

private theorem initial_entry (f : Forest) (count : Nat) (r : Var) (slot : r < f.nodes.size)
    (unknown : (cell f.nodes r).type = none) : (initial f count).watch[r]? = some {} := by
  have mem : (cell f.nodes r,r) ∈ f.nodes.zipIdx := by
    apply Array.mem_of_getElem? (i := r)
    simp [Array.getElem?_zipIdx,cell,slot]
  change (Id.run (forIn f.nodes.zipIdx {} register))[r]? = some {}
  rw [←Array.forIn_toList]
  exact registered _ {} r (.inr ⟨_,Array.mem_toList.mpr mem,unknown⟩)

theorem initial_ready (f : Forest) (count : Nat) (bound : Bounded f.nodes) :
    Ready f.nodes.size f (initial f count) := by
  refine ⟨initial_flags count,?_⟩
  intro v slot r seen
  obtain ⟨rfl,ty⟩ := (live_iff ..).mp seen
  exact ⟨{},initial_entry f count _ (root_bound bound slot) ty⟩

def start (ctx : Data) (work : Agenda) (n : Nat) (rest : List Nat)
    (next : work.todo = n :: rest) : Snapshot work :=
  ⟨{ctx with locals := {}, deferred := ctx.deferred.erase n},
    ⟨{work with current := n, todo := rest, scheduled := work.scheduled.set! n false},
      .inr ⟨rfl, by simp [next]⟩⟩⟩

theorem Ready.pop {ctx : Data} (h : Ready n ctx.forest w) (next : w.todo = i :: rest) :
    let q := start ctx w i rest next
    Ready n q.forest q.pending.queue := by
  have flags : Sound (i::rest,w.scheduled) := by rw [←next]; exact h.flags
  exact ⟨removed flags,h.rooted⟩

theorem PendingAt.pop {ctx : Data} (next : w.todo = j :: rest) (other : i ≠ j)
    (h : PendingAt ctx.forest w v i) :
    let q := start ctx w j rest next
    PendingAt q.forest q.pending.queue v i := by
  rcases h with hit | wait_
  · rw [next,List.mem_cons] at hit
    exact .inl (hit.resolve_left other)
  · exact .inr wait_

end ViveProofs.Inference.Discovery.Watching
