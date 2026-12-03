-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Read

/-! Reusable lookup summaries for the mutable and borrowed internal
    interfaces. Both refine the same independent scan of resident pairs. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Lookup
open Adapter

inductive Mode where | probe | borrowed
  deriving DecidableEq

def args (t : Table) (k : UInt64) : Mode → Slots
  | .probe => #[some t.storage,word (mask t.width),word k,none,none]
  | .borrowed => #[some (.reference t.owner),some (.reference (.word k)),none,none]

def result (t : Table) (k : UInt64) : Mode → Slots
  | .probe => #[some t.storage,word (mask t.width),word k,word (digest k),word (t.cursor k).toUInt64]
  | .borrowed =>
    let slot := t.get k
    #[some (.reference t.owner),some (.reference (.word k)),slot.map (fun _ => .word (t.cursor k).toUInt64),
      slot.map fun v => .reference (Pair.mk k v).record]

structure Certificate (p : Checked) (q : CheckedProc) (mode : Mode) where
  cost : Cost
  probes : ∀ (t : Table), t.Valid → ∀ k policy m, Returns p policy (cost.bound (t.depth k))
    (Machine.frame q (args t k mode)) m (t.get k).isSome (result t k mode) m

open Inspect

private def key : Inspect.Slot := .object (.ref (field .key))
private def input : Mode → Frame
  | .probe => #[storage.symbol,register .mask,register .key,.vacant,.vacant]
  | .borrowed => #[view,key,.vacant,.vacant]
private def output (ok : Bool) : Mode → Frame
  | .probe => #[storage.symbol,register .mask,register .key,register .hash,register .cursor]
  | .borrowed => if ok then #[view,key,register .cursor,.object (.ref bucket)] else #[view,key,.vacant,.vacant]

private theorem fields (x : Sample s) (mode : Mode) :
    (env x).slots (output s.found mode) = result x.table x.key mode := by
  cases mode with
  | probe => rfl
  | borrowed =>
    unfold output result
    rw [x.lookup]
    cases s.found <;> rfl

private def Correct (p : Checked) (q : CheckedProc) (mode : Mode) (s : Status) (n fuel : Nat) :=
  ∀ x : Sample s, x.table.depth x.key = n → Returns p x.policy fuel
    (Machine.frame q (args x.table x.key mode)) x.mem (x.table.get x.key).isSome (result x.table x.key mode) x.mem

private def check [DecidableEq Instr] (p : Checked) (q : CheckedProc) (mode : Mode) (s : Status) :
    Option (Plan (Correct p q mode s)) := do
  let cert ← (reader p s).check q (input mode) (output s.found mode) s.found
  return ⟨cert.cost,fun _ _ enough x eq => by
    rw [←eq] at enough
    have run := (cert.executes x).extend enough
    have found : s.found = (x.table.get x.key).isSome := by rw [x.lookup]; cases s.found <;> rfl
    rw [fields,found] at run
    cases mode <;> exact run⟩

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) (mode : Mode) : Option (Certificate p q mode) := do
  let plan ← Plan.partition Status.all Status.covers (check p q mode)
  return ⟨plan.cost,fun t v k policy m => plan.proves _ _ (Nat.le_refl _) _ (sample t v k policy m) rfl⟩

end Lookup

end Vive.Core.Reference.Library.WordMap
