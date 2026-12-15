-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Locals.Stability
import Vive.Core.Native.ObjectC.Partition.Plan
import Vive.Core.Native.Transfers.Retention

namespace Vive.Core.Native.ObjectC.Group
open Locals (origin after)
open Analysis.Reachable

structure Plan where
  homes : Array (List Nat)
  reads : Option (Array (List Nat)) := none

def guards (table : Plan) (pc : Nat) := table.homes[pc]?.getD []

def needs (table : Plan) (pc i : Nat) : Prop :=
  match table.reads with
  | none => True
  | some rows => i ∈ rows[pc]?.getD []

instance : Decidable (needs t pc i) := by unfold needs; split <;> infer_instance

def carries (tab : Plan) (pc dst : Nat) (pins : List Nat) (given : Option Nat := none) : Prop :=
  ∀ i, needs tab dst i → pins ⊆ guards tab dst ∧ (needs tab pc i ∨ given = some i)

instance : Decidable (carries tab pc dst pins idx) := by
  letI (a b : List Nat) : Decidable (a ⊆ b) :=
    decidable_of_iff (a.all b.contains) (by simp; rfl)
  unfold carries needs
  cases tab.reads
  · simp; infer_instance
  · infer_instance

theorem advance (h : Locals.Frozen parent (needs tab pc) ctx c outer pins)
    (keep : carries tab pc dst pins grant) (created : Locals.Signal parent ctx c outer pins grant) :
    Locals.Frozen parent (needs tab dst) ctx c outer (guards tab dst) := by
  intro i p hit
  obtain ⟨kind,old⟩ := h i p hit
  refine ⟨kind,fun read => ?_⟩
  obtain ⟨sub,source⟩ := keep i read
  exact (source.elim old fun made => (created i made p hit).2).retain sub (fun _ _ => rfl)

theorem carry (h : Locals.Frozen parent (needs tab pc) ctx c outer pins)
    (keep : carries tab pc dst pins) :
    Locals.Frozen parent (needs tab dst) ctx c outer (guards tab dst) :=
  advance h keep (Locals.silent rfl)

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
    (fun (table : Array (List Nat)) (pc,owner) => table.modify pc (owner :: ·)) (Array.replicate q.code.size [])
  return ⟨pins.value,none⟩

/-- Use checked occupancy to propose a smaller pointer set only when a
    home can be overwritten. Each use and edge is checked independently. -/
def Plan.restrict (t : Plan) (q : CheckedProc) (resolve : Unit → Machine.Scope) : Plan := Id.run do
  for ins in q.code, pc in [:q.code.size] do
    if let .step op .. := ins then
      if (Machine.writesSlot op).any ((guards t pc).contains ·) then
        let ctx := resolve ()
        let pointers := Analysis.Indexed.filterMapArray ctx.kinds fun i k =>
          if k.points && (ctx.kind i).points then some i else none
        let reads := q.occupancy.map fun mask => pointers.filter mask.contains
        let kept := t.homes.mapIdx fun site xs => if (reads[site]?.getD []).isEmpty then [] else xs
        return ⟨kept,some reads⟩
  return t

def flow (table : Plan) (pc : Nat) (ins : Instr) (given : Bool → Option Nat := fun _ => none) : Prop :=
  match ins with
  | .jump y => carries table pc y (guards table pc)
  | .step op y n => Locals.free (guards table pc) (Machine.writesSlot op) ∧
      ∀ ok : Bool, carries table pc (if ok then y else n) (after (guards table pc) op ok) (given ok)
  | _ => True

instance : Decidable (flow tab pc ins given) := by unfold flow; split <;> infer_instance

instance : Decidable (Locals.readable ctx (needs tab pc) src) := by
  cases h : tab.reads
  · exact .isTrue (by cases src <;> simp [Locals.readable,needs,h])
  cases src <;> unfold Locals.readable <;> infer_instance

def receives (ctx : Machine.Scope) (tab : Plan) (pc : Nat) (args : List Argument) :=
  ∀ a ∈ args, (ctx.kind a.slot).points → needs tab pc a.slot

instance : Decidable (receives ctx tab pc args) := by
  cases h : tab.reads
  · exact .isTrue (by simp [receives,needs,h])
  unfold receives
  infer_instance

def pointer (ctx : Machine.Scope) (i : Nat) := (ctx.kind i).points

/-- A pointer writeback may expose only inherited storage. If every
    protected slot in the callee is a pointer, none can back a
    direct local loan. -/
def available (ctx : Machine.Scope) (pins : List Nat) (plan : List Argument) (callee : Machine.Scope) (tab : Plan) :=
  ∀ a ∈ plan, a.writes → a.slot ∉ pins ∧
    (pointer ctx a.slot → tab.reads = none ∧ tab.homes.all (fun homes => homes.all (pointer callee)))

instance : Decidable (available ctx pins plan g tab) := by unfold available; infer_instance

end Vive.Core.Native.ObjectC.Group
