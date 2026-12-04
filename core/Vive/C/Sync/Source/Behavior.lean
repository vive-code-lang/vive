-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Realizes
import Vive.C.Sync.Source.Termination
import Vive.C.Sync.Scheduled.Unique

/-! The observable set of a source caller consists of its returned statuses and staged words together with the driver’s actual chronological primitive journal and final atomic table. The typed scheduler attains exactly the histories admitted by the handshake. -/
namespace Vive.C.Sync.Source

open Core.Reference Interleaving
open Segments (span Clock)
open Scheduler (World Activation)
open Runtime (Installed Choices State driver)
open Native (Recipe Keys notes Fresh)
open Joined (Config)
variable {p : Core.Checked} {proc : Ref p} {x : Input} {c : Config} {lib : Installed text} {e : Choices}
  {w : World} {h : State} {cfg : Segments.Options} {admit : Permit}

open Scheduled (Note recorded Records)

def Behavior (lib : Installed text) (p : Core.Checked) (q : Core.CheckedProc) (cfg : Segments.Options)
    (m : Memory) (h : State) (val : Option UInt64) (xs : List Note) (table : Atomic.Heap) :=
  ∃ e pol ticks admit slots mem k, Runtime.Returned lib e p cfg q pol #[none] m h ticks admit val.isSome slots mem k ∧
    slots[0]! = val.map Value.word ∧ recorded h k = xs ∧ k.words = table

theorem ResultAt.behavior (ans : ResultAt lib e proc cfg pol banks w h ticks admit val xs) :
    Behavior lib p proc.body cfg w.memory h val xs h.words := by
  obtain ⟨slots,b,v,k,run,mem,staged,trace,end_⟩ := ans
  refine ⟨e,pol,ticks,admit,slots,v.memory,k,⟨w,v,banks,_,b,rfl,rfl,run⟩,?_,trace.served.2.log,end_⟩
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,staged]

private theorem projected {val : Option UInt64} (prefix_ : Library.Prefix (Joined.output val) slots) :
    slots[0]! = val.map Value.word :=
  prefix_.read 0 (by change 0 < 1; decide)

theorem Behavior.possible (plan : Joined.Certificate p q)
    (out : Behavior lib p q cfg m h val xs table) :
    Joined.Possible plan.config plan.seed h.words xs val ∧ table = h.words := by
  obtain ⟨_,_,_,_,_,_,k,ran,port,rfl,rfl⟩ := out
  obtain ⟨log,posted,result,_,stages,back⟩ := plan.exact_ ran
  rw [posted.log]
  have eq : val = Joined.actual plan.config log := by
    have same := port.symm.trans (projected stages)
    cases val <;> cases hc : Joined.actual plan.config log <;> simp_all
  rw [eq]
  obtain ⟨_,_,ledger⟩ := posted
  exact ⟨result.possible lib.atom ledger.history,back.2⟩

theorem Plan.attains (pl : Plan proc c seed) (active : c.active seed) (story : Joined.Possible c seed h.words xs val) :
    Behavior lib p proc.body cfg mem h val xs h.words := by
  let grants := Vive.Runtime.Service.Grants.ofEntry proc.body.decl.capabilities.entry.model
  let w : World := {memory := mem,protocols := grants.shared}
  let init := Scheduler.privateBanks w (System.initial 1).toArray proc.body.decl.locals.length
  obtain ⟨a,ticks,launch,done_⟩ := pl.realizes lib active story cfg init.2 init.1
  exact done_.behavior

structure Checked (p : Core.Checked) (q : Core.CheckedProc) (name : String) (cfg : Config) (seed : UInt64) where
  proc : Ref p
  rootName : proc.val = name
  selected : proc.body = q
  plan : Plan proc cfg seed

def reference (p : Core.Checked) (name : String) : Option (Ref p) :=
  if hit : (p.findProc? name).isSome then some ⟨name,hit⟩ else none

def select {p : Core.Checked} {name : String} (found : p.findProc? name = some q) (cfg : Config) (seed : UInt64) :
    Core.Result (Checked p q name cfg seed) := do
  let proc : Ref p := ⟨name,by simp only [found,Option.isSome_some]⟩
  return ⟨proc,rfl,Option.some.inj (proc.found.symm.trans found),← certify proc cfg seed⟩

theorem Checked.behaviors {name : String} (src : Joined.Certificate p q) (pl : Checked p q name src.config src.seed) :
    Behavior lib p q cfg mem h val xs table ↔ Joined.Possible src.config src.seed h.words xs val ∧ table = h.words := by
  constructor
  · exact Behavior.possible src
  · rintro ⟨result,rfl⟩
    have ret := pl.plan.attains (cfg := cfg) (mem := mem) (lib := lib) src.enabled result
    rw [pl.selected] at ret
    exact ret

end Vive.C.Sync.Source
