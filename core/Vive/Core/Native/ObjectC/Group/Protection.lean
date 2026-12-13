-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Locals.Stability
import Vive.Core.Native.ObjectC.Partition.Plan
import Vive.Core.Native.Transfers.Retention

namespace Vive.Core.Native.ObjectC.Group
open Locals (origin after)
open Analysis.Reachable

abbrev Plan := Array (List Nat)

private def next (q : CheckedProc) (pc : Nat) : Result (List Nat) := match q.code[pc]? with
  | some (.jump dst) => .ok [dst]
  | some (.step _ y n) => .ok [y,n]
  | _ => .ok []

/-- Each direct loan protects its root home throughout the
    reachable suffix. Callees inherit references to the homes in
    suspended activations. The verifier checks every transition
    against this proposed set before using it as an invariant. -/
def protect (q : CheckedProc) (aliases : Partition.Plan) : Result Plan := do
  let mut table := Array.replicate q.code.size []
  for ins in q.code, i in [:q.code.size] do
    if let .step op y _ := ins then
      if let some root := origin op then
        let owner := match Partition.phase aliases i with
          | some row => if row.slots.contains root then row.owner else root
          | none => root
        for pc in ← reachableFromRoots [y] (next q) do
          if pc < table.size then
            table := table.set! pc (owner :: table[pc]!)
  return table

def guards (table : Plan) (pc : Nat) := table[pc]?.getD []

def flow (table : Plan) (pc : Nat) : Instr → Prop
  | .jump y => guards table pc ⊆ guards table y
  | .step op y n => Locals.free (guards table pc) (Machine.writesSlot op) ∧
      ∀ ok : Bool, after (guards table pc) op ok ⊆ guards table (if ok then y else n)
  | _ => True
instance : Decidable (flow tab pc ins) := by unfold flow; split <;> infer_instance

def pointer (ctx : Machine.Scope) (i : Nat) := (ctx.kind i).points

def available (ctx : Machine.Scope) (pins : List Nat) (plan : List Argument) :=
  ∀ a ∈ plan, a.writes → a.slot ∉ pins ∧ pointer ctx a.slot = false
instance : Decidable (available ctx pins plan) := by unfold available; infer_instance

end Vive.Core.Native.ObjectC.Group
