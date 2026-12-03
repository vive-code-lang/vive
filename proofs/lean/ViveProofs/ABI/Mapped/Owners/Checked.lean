-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Read

/-! A guarded read from a completely initialized private owner
takes its refusal edge before loading an invalid index. A move
transfers all initialized elements and their allocation identity. -/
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

theorem checked (site : w.proc.code[pc]? = some (.step (.load dst d i) y n))
    (fetch : w.worker.fetch (Vive.C.label pc) = some (.owner (.load dst d i (Vive.C.label y) (some (Vive.C.label n)))))
    (h : checks w tbl pc plan dst d i y n) :
    Moves schema w tbl space base policy alloc graph defs pc slots mem cells l := by
  obtain ⟨owned,index,all,sized,yes,pass,no,miss⟩ := h
  obtain ⟨id,data,words,src,val,rep⟩ := retained c.held owned
  obtain ⟨j,idx,at_⟩ := Holds.wordAt c.held index
  by_cases lt : j.toNat < plan.count
  · obtain ⟨v,actual,logical⟩ := read rep lt (Contents.known all lt)
    have raw : runOp policy slots mem (.load dst d i) = .ok ⟨true,slots.set! dst (some (.word v)),mem⟩ := by
      simp [runOp,readWords,val,at_,view _ _ logical,bind,Except.bind,pure,Except.pure]
    have physical : step alloc space defs w.worker ⟨Vive.C.label pc,cells⟩ [] l =
        atLabel w y (Body.put cells dst (.word v)) l := by
      apply movedOwner fetch
      simp [Vive.C.Mapped.Owners.Operation.execute,fetched src,idx,rep.physical,Nat.not_le.mpr lt,actual]
    have capacity : dst < slots.size := c.size ▸ sized.1
    exact advance (dst := y) c site raw rfl physical yes.1 (by simp)
      (Holds.restrict (Holds.overwrite c.held capacity (.word (n := v))) yes.2) rfl c.paired
      (c.balance.atNext pass.1) (by rw [pass.2]; trivial)
  · have empty : words.toSubarray[j.toNat]? = none := by
      rw [getElem?_neg]
      simpa [Array.toSubarray,Subarray.size,rep.logical] using lt
    have raw : runOp policy slots mem (.load dst d i) = .ok ⟨false,slots,mem⟩ := by
      simp [runOp,readWords,val,at_,empty,bind,Except.bind,pure,Except.pure]
    have physical : step alloc space defs w.worker ⟨Vive.C.label pc,cells⟩ [] l = atLabel w n cells l := by
      apply movedOwner fetch
      simp [Vive.C.Mapped.Owners.Operation.execute,fetched src,idx,rep.physical,Nat.le_of_not_gt lt]
    exact advance (dst := n) c site raw rfl physical no.1 rfl
      (Holds.restrict c.held no.2) rfl c.paired (c.balance.atNext miss.1) (by rw [miss.2]; trivial)

theorem move (site : w.proc.code[pc]? = some (.step (.move src dst) y n))
    (fetch : w.worker.fetch (Vive.C.label pc) = some (.assign dst (.value (.reg src)) (Vive.C.label y)))
    (h : transfers w tbl pc plan src dst y) :
    Moves schema w tbl space base policy alloc graph defs pc slots mem cells l := by
  obtain ⟨live,capacity,within,ok⟩ := h
  obtain ⟨x,v,hx,hv,rep⟩ := Holds.get c.held live
  have raw : runOp policy slots mem (.move src dst) = .ok ⟨true,(slots.set! src none).set! dst (some v),mem⟩ := by
    simp [runOp,hv,bind,Except.bind,pure,Except.pure]
  have physical : step alloc space defs w.worker ⟨Vive.C.label pc,cells⟩ [] l = atLabel w y (Body.put cells dst x) l := by
    apply movedPlain fetch
    simp [Block.execute,Body.Expr.eval,Body.value,hx]
  have bound : dst < (slots.set! src none).size := by simpa [c.size] using capacity
  exact advance (dst := y) c site raw rfl physical within.1 (by simp)
    (Holds.restrict (Holds.overwrite (Holds.lost c.held none) bound rep) within.2) rfl c.paired
    (c.balance.atNext ok.1) (by rw [ok.2]; trivial)

end ViveProofs.ABI.Mapped.Owners
