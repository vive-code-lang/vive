-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Typed.Completion
import Vive.Core.Reference.Interleaving.Segments.Terminal

/-! A receipt on every instruction clock determines the exact outcome of any terminating source run. Replaying its finite priority prefix as an interval and comparing the two terminal states identifies all returned values, the typed raw journal and the final tables. The statement applies to an arbitrary stop, including an initially unknown status. -/
namespace Vive.C.Sync.Carried.Typed

open Core.Reference Interleaving
open Core.Reference.Library
open SharedCell (Content world Cells atom share held key)
open Scheduler (World Activation)
open Segments (Clock span)
open Runtime (Installed driver)
open Adapter (Env Payload Fields)
variable {p : Core.Checked} {x : Sample} {r : Role} {d : Decision}

variable {lib : Installed text} {e : Runtime.Choices} {h k : Host}
variable {f : Ref p}
variable {s : Scenario} {old : Value} {j : Shared.External} {w : World} {cfg : Options} {name : String}

def Result (s : Scenario) (x : Sample) (h : Host) (count : Nat) (table : Shared.Heap Value)
    (stop : Machine.Stop) (w : World) (last : Host) :=
  ∃ slots_,
    stop = .returned s.decision.ok slots_ ∧ Prefix (slots x s.role s.decision.ok) slots_ ∧
      w.memory = finalMem x.policy x.mem s.role s.decision ∧ last.heap = table ∧ last.words = h.words ∧
      journal last = journal h ++ (s.role.calls s.decision (s.count count)).filterMap (note x)

theorem all (valid : ∀ clk, Receipt q x s n lib e p cfg banks admit clk w h table)
    (ret : Hosted.run (driver lib e) p cfg x.policy (entry q x s.role banks) (w,h) ticks admit =
      .ok (.returned stop grants bs,v,k)) :
    grants = noGrants ∧ Result s x h n table stop v k := by
  rw [←Segments.interval ticks] at ret
  obtain ⟨i,slots,_,_,_,got,out,mem,heap,hist,words,_⟩ := valid (Segments.clock ticks)
  cases Segments.same ret got
  exact ⟨rfl,slots,rfl,out,mem,heap,words,hist⟩

end Vive.C.Sync.Carried.Typed
