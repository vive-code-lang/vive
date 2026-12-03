-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Settlement
import Vive.Core.Reference.Library.TaskGroup.Group.Run
import Vive.Core.Reference.Interleaving.CallTree.Caller

/-! Select the public task_group body and the serial closures
    of its query, creation and recovery methods. The fourth
    call uses the recursively scheduled worker team. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Public

open Interleaving.CallTree (Chain Selection serial select? projectedOracle)
open Interleaving.Hosted (Driver)
open Dialogue (Method)
open Inventory (Scene)
variable {d : Driver σ} {load : σ → Store} {l : Group.Linked source p q}
  {f : Method p dst} {r t : Claim.Request}

open Interleaving.CallTree (linear cut)
open Provider (Execution)
variable {x : Group.Input}

def bindings (l : Group.Linked source p q) : Group.Bindings :=
  ⟨.external l.query.name,.external l.create.name,.external l.workers.name,.external l.recover.name⟩

structure Plan (l : Group.Linked source p q) where
  caller : linear p q
  body : Dialogue.dialogue? (bindings l).script.ports (Interleaving.CallTree.boundary p) q (Group.inputs 0) = some (bindings l).script
  query : Selection p l.query.name serial
  create : Selection p l.create.name serial
  recover : Selection p l.recover.name serial
  workers : Team l.dispatch

def plan? (l : Group.Linked source p q) : Option (Plan l) := do
  if shell : linear p q ∧
      Dialogue.dialogue? (bindings l).script.ports (Interleaving.CallTree.boundary p) q (Group.inputs 0) = some (bindings l).script then
    return ⟨shell.1,shell.2,←select? p l.query.name serial,←select? p l.create.name serial,←select? p l.recover.name serial,
      ←team? l.dispatch⟩
  none

theorem child (plain : f.proc.decl.nativeLeaf = none)
    (call_ : (Dialogue.Target.external f.name).invoke (Interleaving.CallTree.boundary p) policy (cut d load p configured) args m h stop mem k) :
    ∃ ok slots, stop = .returned ok slots ∧ Interleaving.CallTree.Returned d load p configured f.proc args m h ⟨ok,slots,mem⟩ k := by
  obtain ⟨out,ran,rfl,rfl⟩ := call_
  exact ⟨_,_,rfl,(Interleaving.CallTree.cut_at f.found plain).mp ran⟩

theorem ordinary (select_ : Selection p f.name serial) (plain : f.proc.decl.nativeLeaf = none)
    (call_ : (Dialogue.Target.external f.name).invoke (Interleaving.CallTree.boundary p) policy (cut d load p configured) args m h stop mem k) :
    dst.invoke p configured (projectedOracle d load) args m h stop mem k := by
  obtain ⟨ok,slots,rfl,child_⟩ := child plain call_
  exact (f.execution plain).mpr (select_.serialized f.found plain child_)

structure Service (l : Group.Linked source p q) (x : Group.Input) (d : Driver σ) (load : σ → Store) : Prop where
  ports : Group.Supply l x (projectedOracle d load) id
  valid : l.valid x.prepared
  published : Publication p d
  effects : ProviderEffects d load

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Public
