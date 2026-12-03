-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Physical

/-! A snapshot of all lanes' outstanding guards and jobs.
    While a queue is held, its guard records the remaining
    prefix. A reserved result names its job in exactly one
    outstanding credit until the corresponding fill. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory

open Claim (Request Cells)
open Dialogue (Method)
open SharedCell (full)
open Provider.Shared (Cell install)
variable {f : Method p dst} {u : Scope} {start : Request}

def guard : Credit → Option Value
  | .locked r | .checked r _ | .rejected r => some r.original
  | .reserved r => some r.rest
  | _ => none

def pending (i : Nat) : Credit → Option Value
  | .reserved r | .working r | .signalled r => if r.index.toNat = i then some r.item else none
  | _ => none

def shared : Credit → Bool | .share | .pair => true | _ => false
def cloned : Credit → Bool | .pair => true | _ => false
def marked : Credit → Bool | .signalled _ => true | _ => false

def held (cs : Ledger) := cs.filterMap guard
def jobsAt (i : Nat) (cs : Ledger) := cs.filterMap (pending i)
def scope (u : Scope) (cs : Ledger) :=
  {u with shares := u.shares + cs.countP shared, clones := u.clones + cs.countP cloned}

structure Scene where
  jobs : Array Value
  cells : Cells
  flag : Bool

def payload (r : Request) (s : Scene) := Value.buffer r.capacity s.jobs

def bank (ty : Ty) (v : Value) (guards : List Value) : Cell :=
  if guards.isEmpty then .ready ty (full v) else .held ty

def project (u : Scope) (r : Request) (s : Scene) (cs : Ledger) :=
  (scope u cs).state (bank u.element (payload r s) (held cs)) s.flag

inductive Position (f : Method p dst) (policy : RunPolicy) (flag : Bool) :
    Bool → Option Value → List Value → Option (Destination.Cell Value) → Prop where
  | outside : Position f policy flag false none [] none
  | vacant : Position f policy flag true (some job) [] (some .vacant)
  | ticket : Position f policy flag false (some job) [job] (some .reserved)
  | ready (task : Computed f policy job ok v) (failed : ok = false → flag = true) :
    Position f policy flag false (some job) [] (some (.filled (Lane.outcome ok v)))

def Evidence (s : Scene) (initial : Bool) : Credit → Prop
  | .checked _ w => (w ≠ 0 → s.flag = true) ∧ (initial = true → w ≠ 0)
  | .signalled _ => s.flag = true
  | .rejected _ => False
  | .stopped => s.jobs.size = 0 ∨ s.flag = true
  | _ => True

def Failed (cells : Cells) := ∃ (i : Nat) (v : Value), cells[i]? = some (.filled (Lane.outcome false v))

structure Sound (f : Method p dst) (r : Request) (initial : Bool) (s : Scene) (cs : Ledger) : Prop where
  unstarted : s.jobs = r.jobs.extract 0 s.jobs.size
  fixed : initial = true → s.flag = true ∧ s.jobs = r.jobs
  guard_ : held cs = [] ∨ held cs = [payload r s]
  position : ∀ (i : Nat), Position f r.policy s.flag (decide (i < s.jobs.size)) r.jobs[i]? (jobsAt i cs) s.cells[i]?
  evidence : ∀ x ∈ cs, Evidence s initial x
  cause : s.flag = true → initial = true ∨ cs.any marked = true ∨ Failed s.cells

structure Localized (r : Request) (m : Memory) : Prop where
  frame : {m with arenas := r.memory.arenas} = r.memory
  others : ∀ i ≠ r.pool, m.arenas[i]? = r.memory.arenas[i]?

structure Coupled (f : Method p dst) (u : Scope) (r : Request) (initial : Bool) (s : Scene)
    (cs : Ledger) (m : Memory) (store : Store) extends Sound f r initial s cs, Localized r m where
  cells : m.arenas[r.pool]? = some s.cells
  state : store = project u r s cs

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory
