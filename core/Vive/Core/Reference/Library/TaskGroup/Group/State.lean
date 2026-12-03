-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Linked

/-! Describe the public input and the actual allocation requests.
    A prepared arena has one vacant destination for each original
    job. The result count is the number of published values. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open SharedCell.Creation (charged offered)
open Lane (Callback)
open Machine (Stop)

structure Input where
  capacity : Nat
  jobs : Array Value
  fits : jobs.size < 2^64
  token : UInt64
  workers : UInt64
  memory : Memory
  policy : RunPolicy

def Input.count (x : Input) := x.jobs.size.toUInt64
def Input.buffer (x : Input) := Value.buffer x.capacity x.jobs
def Input.finish (x : Input) (buffer : Value) (out : Option Value) : Slots :=
  #[Cancellation.packed x.token,some buffer,word x.workers,out]
def Input.args (x : Input) := x.finish x.buffer none

def Input.direct (x : Input) := Reference.request x.policy x.memory x.jobs.size
def Input.bare (x : Input) := Value.indexed 0 (Array.replicate x.jobs.size none)
def Input.short (x : Input) := x.finish x.buffer (if x.direct.1 then some x.bare else none)

def Input.provided (x : Input) := charged x.memory true
def Input.allocate (x : Input) := Reference.request x.policy x.provided x.jobs.size

def Input.pool (x : Input) := x.allocate.2.nextArena
def descriptor (pool : Nat) := Value.opaque "destinations" pool

def Input.pending (x : Input) : Memory :=
  {x.allocate.2 with
    nextArena := x.pool+1
    arenas := x.allocate.2.arenas.insert x.pool (Array.replicate x.jobs.size .vacant)}

def Input.prepared (x : Input) : Claim.Request :=
  ⟨x.capacity,x.jobs,x.pool,x.pending,x.policy,x.fits⟩

def Input.lanes (x : Input) := if x.count < x.workers then x.count else x.workers
def count (slots : Slots) := slots.foldl (fun n x => if x.isSome then n+1 else n) 0

def results (r : Claim.Request) := Destination.finish r.arena
def published (r : Claim.Request) := Value.indexed (count (results r)) (results r)
def retire (r : Claim.Request) := {r.memory with arenas := r.memory.arenas.erase r.pool}

def Input.active (x : Input) (flag : Bool) := x.workers ≠ 0 ∧ flag = false ∧ x.jobs.size ≠ 0
def live (x : Input) (base : Store) (clones : Nat) (flag : Bool) := base.tokens x.token = some (token clones flag)
def signaled (x : Input) (base : Store) (clones : Nat) (flag : Bool) :=
  {base with tokens := Cancellation.put base.tokens x.token (some (token clones flag))}

def Input.scope (x : Input) (base : Store) (clones : Nat) (ty : Ty) (id : UInt64) : Scope :=
  ⟨base,⟨id,x.token⟩,ty,0,clones⟩

@[simp] theorem Input.count_nat (x : Input) : x.count.toNat = x.jobs.size := UInt64.toNat_ofNat_of_lt' x.fits

theorem Input.pool_eq (x : Input) : x.pool = x.memory.nextArena := by
  unfold pool allocate Reference.request; split <;> rfl

theorem Input.initial (x : Input) : x.prepared.arena = Array.replicate x.jobs.size .vacant := by
  simp [prepared,pending,Claim.Request.arena]

theorem Input.space (x : Input) : Lane.Space x.prepared := by
  intro i hi
  change i < x.jobs.size at hi
  simp [initial,hi]

abbrev Journal (α : Type) := Claim.Request → Bool → α → Claim.Request → Bool → Prop

/-- The observable results of a completed public group, including all
    three allocation failures. Recovery under both exits consumes its
    private descriptor and restores the previous shared-cell bank. -/
inductive Report (work : Journal α) (x : Input) (base : Store) (clones : Nat) (flag : Bool) : Stop → Memory → Store → Prop where
  | disabled (zero : x.workers = 0) : Report work x base clones flag (.returned false x.args) x.memory base
  | direct (enabled : x.workers ≠ 0) (short : flag = true ∨ x.jobs.size = 0) :
    Report work x base clones flag (.returned x.direct.1 x.short) x.direct.2 base
  | decline (enabled : x.active flag) : Report work x base clones flag (.returned false x.args) (charged x.memory false) base
  | denied (enabled : x.active flag) (shared : offered x.policy x.memory) (refused : x.allocate.1 = false) :
    Report work x base clones flag (.returned false x.args) (SharedCell.dispose x.allocate.2) base
  | complete (enabled : x.active flag) (shared : offered x.policy x.memory) (space : x.allocate.1)
      (trace : work x.prepared flag xs t d) (done_ : Lane.ended t d) :
    Report work x base clones flag (.returned true (x.finish t.original (some (published t))))
      (SharedCell.dispose (retire t)) (signaled x base clones d)

def received (work : Journal α) (x : Input) (base : Store) (clones : Nat) (flag : Bool) (load : σ → Store) : Dialogue.Post σ :=
  fun stop mem k => Report work x base clones flag stop mem (load k)

abbrev Outcome (act : Callback) := Report (Lane.History act)
abbrev post {σ : Type} (act : Callback) := received (σ := σ) (Lane.History act)

namespace Outcome
export Report (disabled direct decline denied complete)
end Outcome

end Vive.Core.Reference.Library.TaskGroup.Group
