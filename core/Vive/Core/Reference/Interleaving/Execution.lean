-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Execute
import Vive.Core.Reference.Interleaving.Entry

/-! One invariant from entry through every active, suspended, joined
    and returned state of the real scheduler. -/
namespace Vive.Core.Reference.Interleaving.Execution
open Scheduler (Task World)

structure Certificate (p : Checked) (name : String) where
  proc : CheckedProc
  found : Machine.findProc p name = .ok proc
  body : Worker p proc
  free : proc.decl.capabilities.entry.used = false

def certify (p : Checked) (name : String) : Except Failure (Certificate p name) := do
  match found : Machine.findProc p name with
  | .error message => throw ⟨name,none,message⟩
  | .ok q =>
    if q.decl.isMethod || (p.methods.lookup name).isSome then throw ⟨name,none,"open worker dispatch"⟩
    if free : q.decl.capabilities.entry.used = false then return ⟨q,found,← worker p q,free⟩
    throw ⟨name,none,"entry requires protocol grants"⟩

def Certificate.widths (c : Certificate p name) := Interleaving.widths (inputs p c.proc)

structure Prepared (c : Certificate p name) (args : Slots) (m : Memory) : Prop where
  typed : Realizes args (inputs p c.proc) args
  backed : Backed c.widths args m
  exclusive : Exclusive c.widths c.proc.decl args

theorem Prepared.apart {c : Certificate p name} (ok : Prepared c args m) :
    Separated c.widths (inputs p c.proc) args := by
  refine ⟨fun grant => grantWidth grant,?_⟩
  intro i j n x y ne right
  rw [←grantWidth right]
  exact ok.exclusive i j x y ne (inputs_mutable right)

structure Invariant (c : Certificate p name) (policy : RunPolicy) (args : Slots) (before : Memory)
    (task : Task) (now : Memory) : Prop where
  active : Held policy c.body args task
  prepared : Prepared c args now
  memory : Confined (writes (inputs p c.proc) args) before now

def start (q : CheckedProc) (args : Slots) (banks : Array System.Row) : Task :=
  .active {frame := Machine.frame q args,held := (Runtime.Service.Grants.ofEntry q.decl.capabilities.entry.model).initial 17,banks}

theorem initial {c : Certificate p name} (ready : Prepared c args m) :
    Invariant c policy args m (start c.proc args banks) m := by
  unfold start
  rw [Entry.ungranted _ c.free]
  exact ⟨.running (.here c.body.first (.root rfl) (ready.typed.enter (c.body.ready c.body.first rfl)) .entry),ready,.refl⟩

theorem Invariant.step {c : Certificate p name} (live : Invariant c policy args m t w.memory) :
    ∃ u n, Scheduler.step p cfg policy tick w t = .ok (u,n) ∧
      Invariant c policy args m u n.memory ∧ Access c.widths args w.memory t u n.memory := by
  obtain ⟨u,n,ran,kept,limited,change⟩ := live.active.step (tick := tick) (cfg := cfg) live.prepared.backed live.prepared.apart
  exact ⟨u,n,ran,⟨kept,{live.prepared with backed := live.prepared.backed.kept limited},live.memory.trans limited⟩,change⟩

theorem Invariant.inventory {c : Certificate p name} (live : Invariant c policy args m t now) :
    Inventory p c.proc args (contents t) := live.active.inventory

theorem Invariant.returned {c : Certificate p name}
    (live : Invariant c policy args m (.returned stop authority banks) now) :
    ∃ tag slots, stop = .returned tag slots ∧ authority = noGrants ∧ Arrived p policy c.proc args slots tag := by
  cases live.active with | done done =>
    exact ⟨_,_,rfl,rfl,Held.arrived live.active⟩

theorem Invariant.run {c : Certificate p name} (live : Invariant c policy args m t w.memory) (ticks : List Nat) :
    ∃ u n, Schedule.run p cfg policy t w ticks = .ok (u,n) ∧ Invariant c policy args m u n.memory := by
  induction ticks generalizing t w with
  | nil => exact ⟨t,w,rfl,live⟩
  | cons tick ticks ih =>
    obtain ⟨_,_,step,next,_⟩ := live.step (cfg := cfg) (tick := tick)
    obtain ⟨u,n,ran,state⟩ := ih next
    exact ⟨u,n,by simpa [Schedule.run,step,bind,Except.bind] using ran,state⟩

/-- Every finite schedule succeeds as a prefix. It may still be running.
    Calls and forks can recur with unbounded simultaneous activations. -/
theorem prefixes {c : Certificate p name} (ready : Prepared c args w.memory) (ticks : List Nat) :
    ∃ t n, Schedule.run p cfg policy (start c.proc args banks) w ticks = .ok (t,n) ∧
      Invariant c policy args w.memory t n.memory :=
  (initial ready).run ticks

/-- The built-in runner may exhaust its fuel. Any result it returns is
    ordinary, retains the original permissions and satisfies this invariant. -/
theorem execute {c : Certificate p name} (ready : Prepared c args m)
    (ran : Scheduler.execute p c.proc args (Runtime.Service.Grants.ofEntry c.proc.decl.capabilities.entry.model)
      cfg policy fuel m = .ok out) :
    ∃ tag slots, out.stop = .returned tag slots ∧ out.held = noGrants ∧
      Arrived p policy c.proc args slots tag ∧ Confined (writes (inputs p c.proc) args) m out.memory := by
  have observed := Schedule.executed ran
  let g := Runtime.Service.Grants.ofEntry c.proc.decl.capabilities.entry.model
  let boot := Scheduler.rootBanks c.proc args g m
  change ∃ ticks last w, Schedule.run p cfg policy (start c.proc args boot.1) boot.2 ticks =
    .ok (.returned out.stop out.held last,w) ∧ w.memory = out.memory at observed
  obtain ⟨ticks,last,w,done,same⟩ := observed
  obtain ⟨_,_,seen,live⟩ := prefixes (cfg := cfg) (policy := policy) (w := boot.2) (banks := boot.1) ready ticks
  cases seen.symm.trans done
  obtain ⟨tag,slots,exit,auth,frame⟩ := live.returned
  exact ⟨tag,slots,exit,auth,frame,same ▸ live.memory⟩

/-- Input views can alias without duplicating permission. Every byte
    of an original shared view is stable throughout the execution. -/
theorem Invariant.shared {c : Certificate p name} (live : Invariant c policy args m t n)
    (shared : (inputs p c.proc)[k]! = .bytes k false width) : Untouched c.widths [k] args m n := by
  intro source member v atSource r i byte
  cases List.mem_singleton.mp member
  apply live.memory.outside
  rintro ⟨j,_,w,grant,actual,touched⟩
  have diff : j ≠ k := by intro same; subst j; rw [shared] at grant; cases grant
  exact live.prepared.apart.disjoint j k w v diff grant actual atSource r i touched byte

end Vive.Core.Reference.Interleaving.Execution
