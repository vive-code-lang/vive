-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Locals.Stability
import Vive.Core.Native.ObjectC.Partition.Plan
import Vive.Core.Native.Transfers.Retention

namespace Vive.Core.Native.ObjectC.Group
open Locals (origin after)
open Analysis.Reachable

abbrev Plan := Array (List Nat)

private def next (q : CheckedProc) (entry : Nat × Nat) : Result (List (Nat × Nat)) :=
  let (pc,owner) := entry
  .ok <| match q.code[pc]? with
  | some (.jump dst) => [(dst,owner)]
  | some (.step _ y n) => [(y,owner),(n,owner)]
  | _ => []

/-- Each direct loan protects its owner throughout the reachable
    suffix. Visit each (PC, owner) pair once. The verifier checks
    every transition against the proposed sets. -/
def protect (q : CheckedProc) (aliases : Partition.Plan) : Result Plan := do
  let mut roots := []
  for ins in q.code, i in [:q.code.size] do
    if let .step op y _ := ins then
      if let some root := origin op then
        let owner := match Partition.phase aliases i with
          | some row => if row.slots.contains root then row.owner else root
          | none => root
        roots := (y,owner) :: roots
  let pins ← foldFromRoots roots id (next q)
    (fun (table : Plan) (pc,owner) => table.modify pc (owner :: ·)) (Array.replicate q.code.size [])
  return pins.value

def guards (table : Plan) (pc : Nat) := table[pc]?.getD []

def flow (table : Plan) (pc : Nat) : Instr → Prop
  | .jump y => guards table pc ⊆ guards table y
  | .step op y n => Locals.free (guards table pc) (Machine.writesSlot op) ∧
      ∀ ok : Bool, after (guards table pc) op ok ⊆ guards table (if ok then y else n)
  | _ => True
instance : Decidable (flow tab pc ins) := by
  -- Specialize membership to frame slot numbers.
  letI (a b : List Nat) : Decidable (a ⊆ b) :=
    decidable_of_iff (a.all b.contains) (by simp; rfl)
  unfold flow
  split <;> infer_instance

def pointer (ctx : Machine.Scope) (i : Nat) := (ctx.kind i).points

/-- A pointer writeback may expose only inherited storage. If every
    protected slot in the callee is a pointer, none can back a
    direct local loan. -/
def available (ctx : Machine.Scope) (pins : List Nat) (plan : List Argument) (callee : Machine.Scope) (tab : Plan) :=
  ∀ a ∈ plan, a.writes → a.slot ∉ pins ∧
    (pointer ctx a.slot → tab.all (fun homes => homes.all (pointer callee)))

instance : Decidable (available ctx pins plan g tab) := by unfold available; infer_instance

end Vive.Core.Native.ObjectC.Group
