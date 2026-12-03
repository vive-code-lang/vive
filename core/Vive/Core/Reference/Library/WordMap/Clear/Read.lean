-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Clear.Worker
import Vive.Core.Reference.Library.WordMap.Query
import Vive.Core.Reference.Library.Adapter.Structure

/-! The public clear operation preserves the backing width, publishes
    Ok(Done(0)) and removes all pairs with no allocator effects. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Clear
open Adapter

def args (t : Table) := #[some t.owner,none,none]
def output (t : Table) := #[some (Table.blank t.width).owner,word 0,word 0]

structure Certificate (p : Checked) (proc : CheckedProc) where
  signature : Shape proc false 0 2
  cost : Cost
  clears : ∀ (t : Table), t.width < 2^64 → ∀ policy m,
    Returns p policy (cost.bound t.len) (Machine.frame proc (args t)) m true (output t) m

private structure Sample where
  table : Table
  fit : table.width < 2^64
  policy : RunPolicy
  mem : Memory

private def values (s : Sample) : Env Unit Bool where
  scalar _ := mask s.table.width
  object updated := if updated then (Table.blank s.table.width).storage else s.table.storage
  policy := s.policy
  memory _ := s.mem
  units := s.table.len
private abbrev env (s : Sample) := (values s).structured

private abbrev Part := Payload Unit Bool
private abbrev Frame := Structured Unit Bool
private def argument (updated : Bool) : Frame := #[.object (.atom updated)]
private def owner (updated : Bool) : Part := .tuple [.atom updated,.word (.ref ())]
private def input : Frame := #[(owner false).symbol,.vacant,.vacant]
private def out : Frame := #[(owner true).symbol,.word (.lit 0),.word (.lit 0)]

private theorem result (d : Sample) : (env d).slots out = output d.table := by
  unfold output Table.owner
  rw [Table.blank_width]; rfl

private def summary (worker : Sweep.Certificate proc) : Summary env p (entry env proc (argument false)) m :=
  ⟨true,argument true,m,⟨5,7⟩,false,fun d => by
    change Returns _ _ (5+7*d.table.len) _ _ _ _ _
    rw [Nat.add_comm 5]
    exact worker.sweeps d.fit,by intro h; contradiction⟩

private def reader [DecidableEq Instr] (p : Checked) : Reader env p where
  worker proc s _ := do
    if h : s = argument false then return h ▸ summary (← Sweep.certify? proc).down
    none
  primitive := structured? values

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : Option (Certificate p proc) := do
  if h : Shape proc false 0 2 then
    let cert ← (reader p).check proc input out true
    return ⟨h,cert.cost,fun t fit policy m => by
      have run := cert.executes ⟨t,fit,policy,m⟩
      rw [result] at run
      exact run⟩
  none

end Clear

end Vive.Core.Reference.Library.WordMap
