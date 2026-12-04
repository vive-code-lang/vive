-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Groups.Frames
import ViveProofs.ABI.Mapped.Owners.Read

/-! Move and release an initialized owner descriptor. A move
preserves the data pointer and word contents, and a release
updates the native and Reference receipt logs together. -/
namespace ViveProofs.ABI.Mapped.Owners.Groups

open Vive.Core Native.MappedC
open Native.MappedC.Bodies (Context Inventory Key Row Valid inputs results emit erase hasWord)
open Native.MappedC.Owners.Groups
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Operation Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep Stack Path)

variable {u : Inventory} {key : Key} {g : Group u key} {w : Context}
variable {space : Space} {policy : RunPolicy} {alloc : Allocator} {pc : Nat}
variable {slots : Slots} {mem : Memory} {cells : Cells} {l : Ledger}
variable {ks : List Continuation} {cs : List Body.Saved}

variable (c : Current g space policy w pc slots ks mem cells cs l)
include c

theorem move (site : w.proc.code[pc]? = some (.step (.move src dst) y n))
    (fetch : w.worker.fetch (Vive.C.label pc) = some (.assign dst (.value (.reg src)) (Vive.C.label y)))
    (h : moves w pc src dst y) :
    Progress g space policy alloc w pc slots ks mem cells cs l := by
  obtain ⟨live,capacity,within⟩ := h
  obtain ⟨x,v,hx,hv,rep⟩ := Holds.get c.held live
  have raw : runOp policy slots mem (.move src dst) = .ok ⟨true,(slots.set! src none).set! dst (some v),mem⟩ := by
    simp [runOp,hv,bind,Except.bind,pure,Except.pure]
  have put : (Block.assign dst (.value (.reg src)) (Vive.C.label y)).execute space cells w.worker.vars =
      some ⟨Vive.C.label y,Body.put cells dst x⟩ := by
    simp [Block.execute,Body.Expr.eval,Body.value,hx]
  have bound : dst < (slots.set! src none).size := by simpa [c.size] using capacity.1
  exact advance (dst := y) c site raw rfl (movedPlain fetch put) within.1 (by simp) (Body.unchanged fetch put)
    (Holds.restrict (Holds.overwrite (Holds.lost c.held none) bound rep) within.2) rfl c.paired

theorem drop (site : w.proc.code[pc]? = some (.step (.drop d) y n))
    (fetch : w.worker.fetch (Vive.C.label pc) = some (.owner (.drop d (Vive.C.label y)))) (h : frees w pc d y) :
    Progress g space policy alloc w pc slots ks mem cells cs l := by
  obtain ⟨owned,next⟩ := h
  obtain ⟨id,words,src,val,_⟩ := retained c owned
  let after_ := release (.owner id words) mem
  let book := Vive.C.Mapped.Owners.free l ⟨some id,words.map some⟩
  have same : after_.regions = mem.regions := by simp [after_,release]
  have raw : runOp policy slots mem (.drop d) = .ok ⟨true,slots.set! d none,after_⟩ := by
    simp [after_,runOp,val,bind,Except.bind,pure,Except.pure]
  have physical : step alloc space u.unit w.worker ⟨Vive.C.label pc,cells⟩ cs l =
      atLabel w y (Vive.C.Mapped.Owners.put cells d .empty) book cs := by
    apply movedOwner fetch
    simp [Operation.execute,fetched src,Vive.C.Mapped.Owners.Helpers.specified,book]
  exact advance (dst := y) c site raw rfl physical next.1 (by simp) (kept fetch)
    (transport (Holds.restrict (removed c.held d) next.2) same) same (released c.paired (by simp))

end ViveProofs.ABI.Mapped.Owners.Groups
