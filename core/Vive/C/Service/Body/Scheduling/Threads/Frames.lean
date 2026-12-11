-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Locations
import Vive.C.Service.Body.Scheduling.Frontier
import Vive.C.Service.Body.Scheduling.Inventory

/-!
# The stack frame and captured arguments at a pthread site

A scope retains the enclosing activation, including all suspended
callers, across its two arm executions. Each new pthread receives
the captured right arguments and the entry-time lifetime of each
automatic. A completed arm retains its status and local state.
-/
namespace Vive.C.Service.Body.Scheduling.Threads

structure Saved where
  parent : Thread
  site : Fork
  capture : Option Captured
  owner : Option Path
  deriving DecidableEq

def places (parent : Thread) (capture : Option Captured) := Inventory.thread parent ++ capture.toList.flatMap Inventory.held

def Saved.cells (h : Saved) : List Nat :=
  (places h.parent h.capture).filterMap fun | .cell i => some i | _ => none

structure Lease where
  saved : Saved
  lifetimes : List (Nat × Option Nat)
  deriving DecidableEq

def Lease.parallel (h : Lease) := h.saved.capture.isSome

def rent (w : World) (h : Saved) := Lease.mk h (h.cells.map fun k => (k,w.life[k]?))

structure Result where
  code : Int
  local_ : Body.Local
  deriving DecidableEq

inductive Stage where
  | queued
  | running
  | complete (status : Result)
  deriving DecidableEq

def status : Task → Stage
  | .queued => .queued
  | .done code seen => .complete ⟨code,seen⟩
  | _ => .running

structure Entry where
  lease : Lease
  caller : Stage
  child : Stage
  deriving DecidableEq

def Saved.ofScope (task : Task) (p : Path) (scope : Scope) : Saved :=
  ⟨scope.parent,scope.site,scope.right,Threads.owner task p⟩

def holding (s : State) (p : Path) (scope : Scope) : Lease :=
  rent s.2 (Saved.ofScope s.1 p scope)

def atPath (s : State) (p : Path) : Option Entry :=
  match s.1.locate p with
  | some (.joined scope l r) => some ⟨holding s p scope,status l,status r⟩
  | _ => none

def live (s : State) (p : Path) : Option Lease := (atPath s p).map Entry.lease

theorem site (h : atPath s p = some v) :
    ∃ scope l r, s.1.locate p = some (.joined scope l r) ∧
      v = ⟨holding s p scope,status l,status r⟩ := by
  unfold atPath at h
  split at h
  · exact ⟨_,_,_,by assumption,(Option.some.inj h).symm⟩
  · cases h

theorem live_site (h : live s p = some item) :
    ∃ scope l r, s.1.locate p = some (.joined scope l r) ∧ item = holding s p scope := by
  obtain ⟨entry,at_,key⟩ := Option.map_eq_some'.mp h
  obtain ⟨scope,l,r,where_,rfl⟩ := site at_
  exact ⟨scope,l,r,where_,key.symm⟩

/-- A live lease already records the enclosing owner and the stamps
    at its borrowed cells in the current world. -/
theorem live_origin (h : live s p = some item) :
    item.saved.owner = owner s.1 p ∧ rent s.2 item.saved = item := by
  obtain ⟨_,_,_,_,rfl⟩ := live_site h
  exact ⟨rfl,rfl⟩

theorem absent (miss : p ∉ paths s.1) : atPath s p = none := by
  cases found : atPath s p
  · rfl
  · obtain ⟨_,_,_,there,_⟩ := site found
    exact (miss (includes there)).elim

theorem just_started : atPath (bootAt g a) p = none := absent (by simp [bootAt,paths])

theorem ended (stop_ : s.1.stopped) : atPath s p = none := by
  apply absent
  cases t : s.1 <;> simp_all [Task.stopped,paths]

end Vive.C.Service.Body.Scheduling.Threads
