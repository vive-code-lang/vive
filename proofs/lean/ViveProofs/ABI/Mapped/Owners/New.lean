-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Frame

/-! An allocation establishes a fresh ownership identity on success.
Refusal retains the destination and increments only the nonempty
allocation-attempt count. -/
namespace ViveProofs.ABI.Mapped.Owners

open Vive.Core Native.MappedC.Bodies Native.MappedC.Owners
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Flavor Buffer Data Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep)

variable {schema : Native.MappedC.Schema} {space : Space} {base mem : Memory} {slots : Slots} {cells : Cells}
variable {w : Context} {tbl : Table} {policy : RunPolicy} {alloc : Allocator} {l : Ledger} {plan : Contents}
variable {defs : Body.Unit} {graph : Checked} {pc : Nat}
variable (c : Current schema w tbl space base policy pc slots mem cells l)
include c

theorem allocate (site : w.proc.code[pc]? = some (.step (.alloc d (.lit size)) y n))
    (fetch : w.worker.fetch (Vive.C.label pc) =
      some (.owner (.allocate mode d (.lit size) (Vive.C.label y) (Vive.C.label n))))
    (h : allocates w tbl pc d mode size y n) (decision : Agrees policy alloc l mode.flavor size) :
    Moves schema w tbl space base policy alloc graph defs pc slots mem cells l := by
  obtain ⟨dst,limit,valid,yes,more,last,no,decline⟩ := h
  obtain ⟨ok,mid,book,logical,actual,grant_⟩ := request c.paired decision limit
  let native := Vive.C.Mapped.Owners.Operation.allocate mode d (.lit size) (Vive.C.label y) (Vive.C.label n)
  cases ok with
  | false =>
    have raw : runOp policy slots mem (.alloc d (.lit size)) = .ok ⟨false,slots,mid⟩ := by
      simp [runOp,readArg,newOwner,logical,bind,Except.bind,pure,Except.pure]
    have cRun : native.execute .specified alloc l cells = some (⟨Vive.C.label n,cells⟩,book) := by
      simp [native,Vive.C.Mapped.Owners.Operation.execute,Vive.C.Mapped.Owners.Helpers.specified,Body.word,Body.value,actual]
    exact advance (dst := n) c site raw rfl (movedOwner fetch cRun) no.1 rfl
      (transport (Holds.restrict c.held no.2) grant_.regions) grant_.regions grant_.paired
      (c.balance.refused decline grant_) (by rw [decline.2]; trivial)
  | true =>
    let out := Value.owner mid.owners (Array.replicate size.toNat 0)
    let block := mode.apply (Vive.C.Mapped.Owners.fresh mode.flavor mid.owners size.toNat)
    have raw : runOp policy slots mem (.alloc d (.lit size)) = .ok ⟨true,slots.set! d (some out),grant true mid⟩ := by
      simp [out,runOp,readArg,newOwner,logical,grant,bind,Except.bind,pure,Except.pure]
    have cRun : native.execute .specified alloc l cells = some (⟨Vive.C.label y,Vive.C.Mapped.Owners.put cells d block⟩,book) := by
      simp [native,block,valid,guard,Vive.C.Mapped.Owners.Operation.execute,Vive.C.Mapped.Owners.Helpers.specified,Body.word,Body.value,actual]
    have stored : Rep schema space mem (.owner (.new mode size.toNat)) (some (.owner block)) (some out) :=
      .owner (fresh mode mid.owners size.toNat)
    have inside : d < slots.size := c.size ▸ dst
    exact advance (dst := y) c site raw rfl (movedOwner fetch cRun) yes.1 (by simp)
      (transport (other := grant true mid) (Holds.restrict (Holds.overwrite c.held inside stored) yes.2) grant_.regions) grant_.regions grant_.paired
      (c.balance.issued more grant_) (by rw [last]; trivial)

end ViveProofs.ABI.Mapped.Owners
