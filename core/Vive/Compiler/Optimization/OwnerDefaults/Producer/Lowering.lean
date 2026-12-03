-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Producer.Plan
import Vive.Compiler.Optimization.OwnerDefaults.Certificate
import Vive.Core.Native.BoundsProof

namespace Vive.Compiler.Optimization.OwnerDefaults.Producer
open Core.Initialization

open Core Native Reference
variable {l : Lowering}

structure Inventory (l : Lowering) : Prop where
  bodies : l.workerFrames.map (·.proc) = l.graph.procs
  choices : ∀ w ∈ l.workerFrames, w.freshOwners = Initialization.select (index l.graph) w.proc

theorem inventory (ran : Lowering.prepare source root symbols observe useBanks loans layout inputs config opts separate imports abi = .ok l) : Inventory l := by
  obtain ⟨pr,opt,g,_,workers⟩ := Bounds.prepared_inventory ran
  constructor
  · rw [g,← Optimizer.run_procedures opt,← workers,List.map_map]
    rfl
  · intro f h
    have inside : f.toProcedure ∈ pr.procedures := workers ▸ List.mem_map.mpr ⟨f,h,rfl⟩
    rw [g]
    exact Optimizer.run_fresh opt inside

theorem Inventory.named (inv : Inventory l) :
    l.graph.findProc? name = (l.workerFrames.find? (·.proc.decl.name == name)).map (·.proc) := by
  rw [Checked.findProc?_eq,←inv.bodies,List.find?_map]
  rfl

theorem Inventory.valid (inv : Inventory l) : Valid (selected l) l.graph := by
  intro name pc q i w y z rs found site plan
  unfold selected at plan
  rw [inv.named] at found
  cases worker : l.workerFrames.find? (·.proc.decl.name == name) with
  | none => simp [worker] at found
  | some f =>
    simp only [worker,Option.map_some,Option.some.injEq] at found
    simp only [worker,Option.bind_eq_bind,Option.some_bind] at plan
    have identity := List.find?_some worker
    simp only [beq_iff_eq] at identity
    have current : l.graph.findProc? f.proc.decl.name = some f.proc := by rw [identity,inv.named,worker]; rfl
    rw [inv.choices f (List.mem_of_find?_eq_some worker)] at plan
    obtain ⟨_,_,_,_,instr,accepted⟩ := checked current plan
    have same : f.proc = q := Option.some.inj found
    rw [←same] at site
    cases instr.symm.trans site
    rwa [identity] at accepted

/-- Every selection in a successful lowering is justified directly by
    the compiler worklist. No separate review premise is needed. -/
theorem result (ran : Lowering.prepare source root symbols observe useBanks loans layout inputs config opts separate imports abi = .ok l) (entry : l.graph.findProc? name = some q) :
    exec (selected l) data l.graph policy fuel (Machine.frame q args) [] m =
      Machine.exec l.graph policy fuel (Machine.frame q args) [] m :=
  ((inventory ran).valid.exec (Linked.enter entry) .same fuel).symm

theorem provider_iff (ran : Lowering.prepare source root symbols observe useBanks loans layout inputs config opts separate imports abi = .ok l) (entry : l.graph.findProc? name = some q) :
    Execution (selected l) data l.graph policy oracle (Machine.frame q args) [] m host out mem state ↔
      Provider.Execution l.graph policy oracle (Machine.frame q args) [] m host out mem state :=
  ((inventory ran).valid.executed (Linked.enter entry) .same).symm

end Vive.Compiler.Optimization.OwnerDefaults.Producer
