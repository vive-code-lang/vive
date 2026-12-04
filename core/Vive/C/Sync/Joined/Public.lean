-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Result
import Vive.C.Sync.Joined.Handshake
import Vive.C.Sync.Runtime.Tasks

/-! A package of the source plan, ABI profiles and initial counter condition. The result is determined by the two allocation replies and whether the launch entered its actors. The paired call records every physical invocation. The caller’s previous atomic and shared allocations are all restored. -/
namespace Vive.C.Sync.Joined

open Core.Reference
open Library
open Runtime (Installed Profiles driver)
open Scheduled (Note)
variable {p : Core.Checked} {q : Core.CheckedProc} {lib : Installed text}

structure Certificate (p : Core.Checked) (q : Core.CheckedProc) extends Plan p q where
  profiles : Profiles p
  pure_ : Scheduled.Pure p
  enabled : toPlan.config.active toPlan.seed

def certify? (p : Core.Checked) (q : Core.CheckedProc) : Option (Certificate p q) := do
  guard (q.code.any fun ins => ins matches .step .joinStart ..)
  let plan ← select? p q
  if pr : Profiles p ∧ Scheduled.Pure p ∧ plan.config.active plan.seed then return ⟨plan,pr.1,pr.2.1,pr.2.2⟩
  none

def accepted (log : List Note) := (log.take 2).all (·.reply.ok)
def started (log : List Note) := log.any (·.call.op == .load)
def actual (cfg : Config) (log : List Note) := if accepted log then some (if started log then cfg.final_ else 0) else none

theorem Result.actual (r : Result cfg seed log v) : v = Joined.actual cfg log := by
  cases r <;> try rfl
  simp [Joined.actual,accepted,started,opening,retired,created,cloned,loaded,init,Atomic.Request.op]

def Exact (cfg : Config) (seed : UInt64) (text : String) (h k : Runtime.State) (ok : Bool) (slots : Slots) :=
  ∃ xs, Scheduled.Records text h xs k ∧ Result cfg seed xs (actual cfg xs) ∧
    ok = (actual cfg xs).isSome ∧ Prefix (output (actual cfg xs)) slots ∧ Runtime.Restored h k

theorem Certificate.exact_ (s : Certificate p q)
    (ret : Runtime.Returned lib e p options q settings #[none] m h ticks admit ok slots mem k) :
    Exact s.config s.seed text h k ok slots := by
  obtain ⟨_,_,_,_,_,_,_,ran⟩ := ret
  obtain ⟨xs,val,_,notes,answer,tag,prefix_,tables⟩ := s.toPlan.result s.profiles s.pure_ s.enabled rfl rfl ran
  rw [answer.actual] at tag prefix_ answer
  exact ⟨_,notes,answer,tag,prefix_,tables⟩

def stopExample : Config := ⟨1,7,1,1⟩

theorem stop_value : stopExample.final_ = 8 := rfl

theorem Exact.word (ans : Exact cfg seed text h k true slots) :
    ∃ xs, Scheduled.Records text h xs k ∧ accepted xs ∧ slots[0]! = word (if started xs then cfg.final_ else 0) ∧ Runtime.Restored h k := by
  obtain ⟨xs,rec,_,ok,prefix_,state⟩ := ans
  have yes : accepted xs := by cases a : accepted xs <;> simp [actual,a] at ok ⊢
  rw [actual,if_pos yes] at prefix_
  exact ⟨xs,rec,yes,prefix_.read 0 (by change 0 < 1; decide),state⟩

end Vive.C.Sync.Joined
