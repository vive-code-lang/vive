-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.New
import ViveProofs.ABI.Mapped.Owners.Checked

/-! Instruction-level simulation for the ordinary operations and
the private owner transitions of a complete worker. -/
namespace ViveProofs.ABI.Mapped.Owners

open Vive.Core Native.MappedC.Bodies Native.MappedC.Owners
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Flavor Buffer Data Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep)

private theorem passage_at {proc : CheckedProc} (site : proc.code[pc]? = some i)
    (has : passage t pc i) (run_ : RawStep proc policy pc s dst out) : flow t pc dst := by
  have each {j} (hit : proc.code[pc]? = some j) : passage t pc j := Option.some.inj (site.symm.trans hit) ▸ has
  cases run_ with
  | jump found => exact each found
  | denied found _ | windowRefused found => exact (each found).2
  | op found _ | scheduled found _ | call found _ _ =>
    obtain ⟨pos,neg⟩ := each found
    split <;> assumption
variable {schema : Native.MappedC.Schema} {space : Space} {base mem : Memory} {slots : Slots} {cells : Cells}
variable {w : Context} {tbl : Table} {policy : RunPolicy} {alloc : Allocator} {l : Ledger} {plan : Contents}
variable {defs : Body.Unit} {graph : Checked} {pc : Nat}
variable (c : Current schema w tbl space base policy pc slots mem cells l)
include c

theorem matched (valid : Native.MappedC.Owners.Valid schema w tbl)
    (needed : Needed policy alloc l cells (w.worker.fetch (Vive.C.label pc))) :
    Moves schema w tbl space base policy alloc graph defs pc slots mem cells l := by
  obtain ⟨i,b,src,get,rule⟩ := valid.sites _ c.active
  cases rule with
  | @done flag has closed =>
    refine ⟨.stop (.returned flag slots) mem,?_,?_⟩
    · simp [Reference.Machine.advance,src,pure,Except.pure]
    · rw [returned get]
      exact .returned ⟨Holds.restrict c.held has,c.regions,c.paired,c.balance.done closed⟩
  | ordinary h flow =>
    obtain ⟨_,_,_,⟨took,path⟩,step_,at_,size,held⟩ :=
      Bodies.transition (p := graph) (stack := []) c.size c.held src c.path h
    have after_ := passage_at src flow path
    refine ⟨_,took,?_⟩
    rw [movedPlain get step_]
    exact .active ⟨at_,size,c.path.next path,held,c.regions,c.paired,c.balance.atNext after_.1,by rw [after_.2]; trivial⟩
  | allocate h =>
    rw [get] at needed
    exact allocate c src get h (needed _ rfl)
  | fromWords h =>
    rw [get] at needed
    exact fromWords c src get h needed
  | store h => exact store c src get h
  | load h by_ => exact load c src get h by_
  | checked h => exact checked c src get h
  | move h => exact move c src get h
  | drop h => exact drop c src get h

end ViveProofs.ABI.Mapped.Owners
