-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody.Identity

/-!
# A supplier fault and its lexical caller receipts

The source reservation specifies each caller's contribution to
the release logs and its returned capacity. Every actual fault
has a matching source trace and inventory sequence. Starting
from a lexical trace, the machine realizes the same reservations
in the same caller order. `Ordered` also fixes the sequence
within each caller.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody

open Core Reference
open Paths (Location Focus Event)
open Interruption (Stack Origin Pending)
open Reference.Ownership (Asset)
open Destruction (Inventory)

variable {g : Checked} {ctx : Session g σ} {p : Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}

def Specifies (p : Program) (supply : Supply σ) (issues : Interruption.Failures σ) (entry : Focus σ)
    (events : List (Event σ)) (origin : Origin σ) (msg : String) (receipts : List Inventory) :=
  Interruption.Reaches p supply issues entry events origin ∧ origin.cause = .fault msg ∧ Fits entry events origin receipts

def Prescribed (p : Program) (ctx : Session g σ) :=
  Specifies p (p.environment ctx) (Interruption.SupplyFailure g ctx.policy ctx.oracle) (Interruption.Input ctx)

def Issued (p : Program) (ctx : Session g σ) (events : List (Event σ)) (origin : Origin σ)
    (msg : String) (receipts : List Inventory) :=
  ∃ ks, Interruption.Unwind p ctx (Location.initial ctx) events origin ks msg ∧
    receipts.map amounts = ks.map stock ∧ apply receipts = ParallelReturn.unwind ks

theorem Issued.prescribed (proof : Issued p ctx events origin msg receipts) (credit : Funding ctx) :
    Prescribed p ctx events origin msg receipts := by
  obtain ⟨_,given,rows,_⟩ := proof
  exact ⟨given.cut,given.caused,rows.trans (unwind credit given).symm⟩

theorem Issued.execution (proof : Issued p ctx events origin msg receipts) :
    Interruption.Fault ctx msg (apply receipts origin.mem) origin.host := by
  obtain ⟨_,cut,_,eq⟩ := proof
  rw [eq]
  exact cut.execution

theorem Prescribed.issue (src : Prescribed p ctx events origin msg receipts) (credit : Funding ctx)
    (family : Family p g) (own : (p.definition ctx.root).isSome) :
    ∃ actual, Issued p ctx events origin msg actual ∧ actual.map amounts = receipts.map amounts := by
  obtain ⟨_,cut⟩ := Interruption.Observed.unwind (p := p) (ctx := ctx) (a := Location.initial ctx) src.1 family (Paths.initial family own) src.2.1
  obtain ⟨out,ok,done⟩ := inventories _
  refine ⟨out,⟨_,cut,ok,done⟩,?_⟩
  exact (ok.trans (unwind credit cut).symm).trans src.2.2.symm

theorem Prescribed.ordered (src : Prescribed p ctx events origin msg receipts) (credit : Funding ctx)
    (family : Family p g) (own : (p.definition ctx.root).isSome) (order : Ordered (Interruption.Input ctx) events origin) :
    Issued p ctx events origin msg receipts := by
  obtain ⟨actual,run,eq⟩ := src.issue credit family own
  have same := Fits.unique (eq.trans src.2.2) src.2.2 order
  rw [← same]
  exact run

theorem actual_iff (family : Family p g) (ctx : Session g σ) (own : (p.definition ctx.root).isSome) :
    Interruption.Fault ctx msg n k ↔ ∃ events origin receipts, Issued p ctx events origin msg receipts ∧
      apply receipts origin.mem = n ∧ origin.host = k := by
  constructor
  · intro run
    obtain ⟨ev,ori,ks,cut,rfl,host⟩ := (family.interruptions ctx own).unwind_iff.mp run
    obtain ⟨receipts,same,back⟩ := inventories ks
    exact ⟨ev,ori,receipts,⟨ks,cut,same,back⟩,by rw [back],host⟩
  · rintro ⟨_,_,_,proof,rfl,rfl⟩
    exact proof.execution

theorem exact_iff (family : Family p g) (ctx : Session g σ) (own : (p.definition ctx.root).isSome) (credit : Funding ctx)
    (order : Ordered (Interruption.Input ctx) events origin) :
    Prescribed p ctx events origin msg receipts ↔ Issued p ctx events origin msg receipts :=
  ⟨fun src => src.ordered credit family own order,fun actual => actual.prescribed credit⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Custody
