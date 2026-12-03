-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Checksum.Plan
import Vive.Core.Reference.Library.TaskGroup.Budget

/-! The two arrays retire their own capacity. Failure
    spends at most three allocation attempts. Success
    spends three and one arena identity for a nonempty
    batch, with zero charge for an empty batch. -/
namespace Vive.Core.Reference.Library.TaskGroup.Checksum

open Scheduled.Public (Report charged)
variable {x : Request} {l : Group.Linked source p q}

def Request.funded (x : Request) := {x with mem := x.init.2}
def Request.resultMemory (x : Request) := Budget.result x.size false x.mem
def Refused (x : Request) := Budget.Refused 3 x.mem
def Delivered (x : Request) := Budget.Delivered x.size x.workers false x.mem

def storage (x : Request) (tag : Bool) := if tag then Delivered x else Refused x
def slots (x : Request) (tag : Bool) := if tag then x.output else x.args
def ReturnedAs (x : Request) (before : Store) (stop : Machine.Stop) (mem : Memory) (after : Store) :=
  after = before ∧ ∃ tag, Lane.ReturnsAs stop tag (slots x tag) ∧ storage x tag mem

theorem unavailable : Refused x x.mem := Budget.unavailable
theorem refused (bad : x.init.1 = false) : Refused x x.init.2 := Budget.denied (by decide) bad

theorem decline (ok : x.init.1 = true)
    (charged_ : ∃ i, i ≤ 2 ∧ m = {x.init.2 with attempts := x.init.2.attempts+i}) : Refused x (x.release m) :=
  Budget.declined ok charged_

theorem deliver (ok : x.init.1 = true) (h : Report l x.funded.group base clones false (.returned true slots_) m after) :
    Delivered x (x.release (x.release m)) := Budget.delivered ok h rfl x.funded.length

end Vive.Core.Reference.Library.TaskGroup.Checksum
