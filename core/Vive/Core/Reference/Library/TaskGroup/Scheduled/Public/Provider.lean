-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Transitions

/-! The raw group contract implies the worker methods'
    reply shapes and the effects used in the global
    inventory proof. The host projection accounts for
    additional driver state such as retry counters. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Public

open Interleaving.CallTree (Chain Selection serial select? projectedOracle)
open Interleaving.Hosted (Driver)
open Dialogue (Method)
open Inventory (Scene)
variable {d : Driver σ} {load : σ → Store} {l : Group.Linked source p q}
  {f : Method p dst} {r t : Claim.Request}
open Provider (Oracle)
open SharedCell (Binding Available full)
variable {x : Group.Input} {oracle_ : Oracle Store} {op : SharedCell.Operation} {id_ : UInt64}
  {before after : Store} {v : Value} {m : Memory} {out : Effect}

open Interleaving.CallTree (Waiting)
variable (c : Contract l x (projectedOracle d load))

private theorem project (sent : oracle d leaf args m h out k) :
    projectedOracle d load leaf args m (load h) out (load k) := by
  obtain ⟨decl,profile,ran⟩ := sent
  exact ⟨decl,profile,h,k,rfl,rfl,ran⟩

include c

theorem Contract.published : Publication p d := fun name q leaf loc profile args m h out k sent =>
  (c.ports 0).abi name q leaf loc profile args m (load h) out (load k) (project sent)

theorem Contract.provides (wait : Waiting d load) : ProviderEffects d load where
  wait := wait
  reply := by
    intro decl args m h out k sent
    simp only [observe]
    cases leaf : decl.nativeLeaf
    · exact .step .other .nil
    rename_i role
    cases role <;> try exact .step .other .nil
    apply c.effects
    exact ⟨decl,leaf,h,k,rfl,rfl,sent⟩

theorem Contract.service (valid : l.valid x.prepared) (wait : Waiting d load) : Service l x d load :=
  ⟨c,valid,c.published,c.provides wait⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Public
