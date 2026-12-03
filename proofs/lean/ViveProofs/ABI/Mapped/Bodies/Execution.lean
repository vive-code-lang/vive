-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Bodies.Stack

/-!
# Agreement of a complete mapped worker group

Fuel counts one label on the C side and one Reference instruction,
including a nested call or return. At every budget the machines are
either both continuing or have returned the same status. In the
latter case all declared live outputs have their specified logical
representation and application memory is intact.
-/
namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native.MappedC Native.MappedC.Bodies Reference Reference.Machine
open Vive.C.Mapped
open Body (Cells Space)
variable {u : Inventory} {top : Key} {g : Group u top} {space : Space} {mem : Memory} {policy : RunPolicy}

def Status (schema : Schema) (proc : CheckedProc) (space : Space) (mem : Memory) (logical : Result (Stop × Memory)) : Body.State → Prop
  | .undefined => False
  | .running .. => logical = .error "value execution exhausted its instruction fuel"
  | .returned b cells => ∃ slots, logical = .ok (.returned b slots,mem) ∧
      Holds schema space mem (results proc b) cells slots

abbrev Agreement (g : Group u top) := Status u.schema g.root.proc

private def resume (u : Inventory) (policy : RunPolicy) (fuel : Nat) : Next → Result (Stop × Memory)
  | .next f stack mem => exec u.graph policy fuel f stack mem
  | .stop out mem => .ok (out,mem)

private theorem advance_eq (h : advance u.graph policy f stack m = .ok next) :
    resume u policy (n+1) (.next f stack m) = resume u policy n next := by
  rw [resume,exec,h]
  cases next <;> rfl

private theorem forward (h : Related g space mem policy src native) (fuel : Nat) :
    Agreement g space mem (resume u policy fuel src) (Body.run space u.unit fuel native) := by
  induction fuel generalizing src native with
  | zero =>
    cases h with
    | returned out => exact ⟨_,rfl,out⟩
    | running => rfl
  | succ n ih =>
    cases h with
    | returned out => exact ⟨_,rfl,out⟩
    | running valid pc len path held stack =>
      obtain ⟨_,takes,pair_⟩ := matched valid pc len path held stack
      rw [advance_eq takes,Body.run]
      exact ih pair_

theorem agreementFor {types : Body.Products} (g : Group (withSchema graph schema texts types) (name,symbol))
    (size : args.size = g.root.proc.decl.args.length)
    (entry : Holds schema space mem (inputs g.root.proc) cells (entrySlots g.root.proc args))
    (fuel : Nat) :
    Agreement g space mem (exec graph policy fuel (frame g.root.proc args) [] mem)
      (Body.invoke space texts symbol cells fuel (types := types)) :=
  forward (initial g size entry) fuel

theorem unit_agreement (g : Group (unitInventory graph unit_) (name,symbol))
    (size : args.size = g.root.proc.decl.args.length)
    (entry : Holds ⟨graph.records,{}⟩ space mem (inputs g.root.proc) cells (entrySlots g.root.proc args))
    (fuel : Nat) :
    Agreement g space mem (exec graph policy fuel (frame g.root.proc args) [] mem)
      (Body.invoke space unit_.definitions symbol cells fuel (types := Body.products unit_.declarations)) :=
  agreementFor g size entry fuel

theorem agreement (g : Group (inventory graph binding texts) (name,symbol))
    (size : args.size = g.root.proc.decl.args.length)
    (entry : Holds ⟨graph.records,binding⟩ space mem (inputs g.root.proc) cells (entrySlots g.root.proc args))
    (fuel : Nat) :
    Agreement g space mem (exec graph policy fuel (frame g.root.proc args) [] mem)
      (Body.invoke space texts symbol cells fuel) :=
  agreementFor g size entry fuel

end ViveProofs.ABI.Mapped.Bodies
