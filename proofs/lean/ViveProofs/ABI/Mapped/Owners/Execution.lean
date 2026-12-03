-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Steps
import ViveProofs.ABI.Mapped.Bodies.Calls

/-! The parsed owner worker and the source take one step at each
instruction budget. On return every result is represented, the
original regions survive, the owner counts balance and the release
order is identical. -/
namespace ViveProofs.ABI.Mapped.Owners

open Vive.Core Native.MappedC.Bodies Native.MappedC.Owners
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Flavor Buffer Data Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep)

open Native.MappedC (Schema)
variable {schema : Schema} {space : Space} {base : Memory} {policy : RunPolicy}
variable {w : Context} {tbl : Table} {alloc : Allocator}

def Status (schema : Schema) (w : Context) (space : Space) (base : Memory)
    (logical : Result (Stop × Memory)) : Vive.C.Mapped.Owners.State → Prop
  | (.undefined,_) => False
  | (.running ..,_) => logical = .error "value execution exhausted its instruction fuel"
  | (.returned b cells,l) => ∃ slots mem,
    logical = .ok (.returned b slots,mem) ∧ Finished schema w space base b slots mem cells l

private def resume (graph : Checked) (policy : RunPolicy) (fuel : Nat) : Next → Result (Stop × Memory)
  | .next f stack mem => exec graph policy fuel f stack mem
  | .stop out mem => .ok (out,mem)

private theorem resume_eq (h : Reference.Machine.advance graph policy f stack m = .ok next) :
    resume graph policy (n+1) (.next f stack m) = resume graph policy n next := by
  rw [resume,exec,h]
  cases next <;> rfl

private theorem forward (valid : Native.MappedC.Owners.Valid schema w tbl)
    (h : Related schema w tbl space base policy src native) (permit : Compatible policy alloc space defs fuel native) :
    Status schema w space base (resume graph policy fuel src)
      (Vive.C.Mapped.Owners.run .specified alloc .specified space defs fuel native) := by
  induction fuel generalizing src native with
  | zero =>
    cases h with
    | returned out => exact ⟨_,_,rfl,out⟩
    | active => rfl
  | succ n ih =>
    cases h with
    | returned out => exact ⟨_,_,rfl,out⟩
    | active c =>
      obtain ⟨next,took,step_⟩ := matched (graph := graph) (defs := defs) c valid permit.1
      rw [resume_eq took]
      exact ih step_ permit.2

theorem initial (g : Native.MappedC.Owners.Certificate u key) (empty : Paired {} base)
    (size : args.size = g.root.proc.decl.args.length)
    (entry : Holds u.schema space base (inputs g.root.proc) cells (entrySlots g.root.proc args)) :
    Related u.schema (extend g.root g.table) g.table space base policy
      (.next (frame g.root.proc args) [] base) (Body.start u.unit key.2 cells,{}) := by
  obtain ⟨clear_,trace,_,label,start⟩ := g.checked.start
  change g.root.worker.entry = _ at label
  simp only [Body.start,(Inventory.contains g.selected).2,label]
  exact .active ⟨start.1,Bodies.entry_size size,.enter (Bodies.entry_size size),entry.restrict start.2,
    rfl,empty,.initial clear_,by rw [trace]; trivial⟩

def compatibleCall (policy : RunPolicy) (alloc : Allocator) (space : Space) (texts : List String)
    (symbol : String) (cells : Cells) (fuel : Nat) :=
  let unit := Body.parseUnit texts
  Compatible policy alloc space unit fuel (Body.start unit symbol cells,{})

theorem agreement (g : Native.MappedC.Owners.Certificate (inventory graph binding texts) (name,symbol))
    (empty : Paired {} base) (size : args.size = g.root.proc.decl.args.length)
    (entry : Holds ⟨graph.records,binding⟩ space base (inputs g.root.proc) cells (entrySlots g.root.proc args))
    (sync : compatibleCall policy alloc space texts symbol cells fuel) :
    Status ⟨graph.records,binding⟩ (extend g.root g.table) space base
      (exec graph policy fuel (frame g.root.proc args) [] base)
      (Vive.C.Mapped.Owners.invoke .specified alloc .specified space texts symbol cells fuel) :=
  forward g.checked (initial g empty size entry) sync

theorem agreement_unit {u : Inventory} {key : Key} (g : Native.MappedC.Owners.Certificate u key)
    (empty : Paired {} base) (size : args.size = g.root.proc.decl.args.length)
    (entry : Holds u.schema space base (inputs g.root.proc) cells (entrySlots g.root.proc args))
    (sync : Compatible policy alloc space u.unit fuel (Body.start u.unit key.2 cells,{})) :
    Status u.schema (extend g.root g.table) space base (exec u.graph policy fuel (frame g.root.proc args) [] base)
      (Vive.C.Mapped.Owners.run .specified alloc .specified space u.unit fuel (Body.start u.unit key.2 cells,{})) :=
  forward g.checked (initial g empty size entry) sync

end ViveProofs.ABI.Mapped.Owners
