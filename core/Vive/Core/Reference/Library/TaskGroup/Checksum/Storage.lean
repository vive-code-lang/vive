-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Checksum.Plan

/-! The two arrays retire their own capacity. Failure
    spends at most three allocation attempts. Success
    spends three and one arena identity for a nonempty
    batch, with zero charge for an empty batch. -/
namespace Vive.Core.Reference.Library.TaskGroup.Checksum

open Scheduled.Public (Report charged)
variable {x : Request} {l : Group.Linked source p q}

def Request.funded (x : Request) := {x with mem := x.init.2}
def Request.resultMemory (x : Request) :=
  {x.mem with
    attempts := x.mem.attempts + if x.size = 0 then 0 else 3
    nextArena := x.mem.nextArena + if x.size = 0 then 0 else 1}

def Refused (x : Request) (m : Memory) := ∃ k, k ≤ 3 ∧ m = {x.mem with attempts := x.mem.attempts+k}
def Delivered (x : Request) (m : Memory) :=
  x.workers ≠ 0 ∧ {m with arenas := x.mem.arenas} = x.resultMemory ∧
    (x.mem.arenas[x.mem.nextArena]? = none → ∀ i : Nat, m.arenas[i]? = x.mem.arenas[i]?)

def storage (x : Request) (tag : Bool) := if tag then Delivered x else Refused x
def slots (x : Request) (tag : Bool) := if tag then x.output else x.args
def ReturnedAs (x : Request) (before : Store) (stop : Machine.Stop) (mem : Memory) (after : Store) :=
  after = before ∧ ∃ tag, Lane.ReturnsAs stop tag (slots x tag) ∧ storage x tag mem

theorem unavailable : Refused x x.mem := ⟨0,by decide,rfl⟩

private theorem request (x : Request) :
    x.init.2 = {x.mem with
      attempts := x.mem.attempts + if x.size = 0 then 0 else 1
      held := x.mem.held + if x.init.1 then x.size else 0} := by
  unfold Request.init Reference.request
  by_cases h : x.size = 0
  · simp [h]
  simp [h]; split <;> rfl

theorem refused (bad : x.init.1 = false) : Refused x x.init.2 := by
  rw [request,bad]
  refine ⟨if x.size = 0 then 0 else 1,by split <;> decide,rfl⟩

theorem decline (ok : x.init.1 = true)
    (charged_ : ∃ i, i ≤ 2 ∧ m = {x.init.2 with attempts := x.init.2.attempts+i}) : Refused x (x.release m) := by
  obtain ⟨i,fit,rfl⟩ := charged_
  rw [request,ok]
  refine ⟨(if x.size = 0 then 0 else 1)+i,by split <;> omega,?_⟩
  simp [Request.release,Nat.add_assoc]

private theorem enabled (h : Report l y base clones flag (.returned true out_) m after) : y.workers ≠ 0 := by
  generalize eq : Machine.Stop.returned true out_ = stop at h
  cases h with
  | direct on _ => exact on
  | complete on _ _ _ _ => exact on.1
  | disabled _ | decline _ | denied _ _ _ => cases eq

private theorem disposition (ok : x.init.1 = true) :
    x.release (x.release (charged x.funded.group false)) = x.resultMemory := by
  simp only [charged,Request.length,Request.release,Request.resultMemory,Bool.false_eq_true,↓reduceIte,or_false]
  rw [show x.funded.size = x.size from rfl,show x.funded.group.memory = x.init.2 from rfl,request,ok]
  by_cases h : x.size = 0 <;> simp [h,Nat.add_assoc]; omega

theorem deliver (ok : x.init.1 = true) (h : Report l x.funded.group base clones false (.returned true slots_) m after) :
    Delivered x (x.release (x.release m)) := by
  have mem : x.funded.group.memory = x.init.2 := rfl
  have arenas : x.funded.group.memory.arenas = x.mem.arenas := by rw [mem,request]
  have pool : x.funded.group.pool = x.mem.nextArena := by rw [Group.Input.pool_eq,mem,request]
  refine ⟨enabled h,?_,?_⟩
  · rw [←disposition ok,←h.storage,arenas]; rfl
  · intro fresh i
    have avail : x.funded.group.memory.arenas[x.funded.group.pool]? = none := by rw [arenas,pool,fresh]
    exact (h.arenas avail i).trans (congrArg (fun a => a[i]?) arenas)

end Vive.Core.Reference.Library.TaskGroup.Checksum
