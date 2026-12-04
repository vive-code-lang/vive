-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Frame

/-! A validated subscript writes the same logical and physical word.
The next instruction can read that word through its original
operand while the owner and the operand retain their values. -/
namespace ViveProofs.ABI.Mapped.Owners

open Vive.Core Native.MappedC.Bodies Native.MappedC.Owners
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Flavor Buffer Data Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep)

theorem fetched {cells : Cells} (at_ : cells d = some (.owner b)) : Vive.C.Mapped.Owners.buffer cells d = some b := by
  simp [Vive.C.Mapped.Owners.buffer,at_]

theorem room {slots : Slots} (has : liveAt slots d = .ok v) : d < slots.size := by
  by_cases outside : d < slots.size
  · exact outside
  simp [liveAt,getElem?_neg slots d outside] at has

private theorem same {x : Arg} (sep : x ≠ .reg d) : Body.value (Vive.C.Mapped.Owners.put s d b) x = Body.value s x := by
  cases x with
  | lit _ => rfl
  | reg i =>
    have dist : i ≠ d := by intro h; exact sep (by rw [h])
    simp [Body.value,Vive.C.Mapped.Owners.put,Body.put,dist]

variable {schema : Native.MappedC.Schema} {space : Space} {base mem : Memory} {slots : Slots} {cells : Cells}
variable {w : Context} {tbl : Table} {policy : RunPolicy} {alloc : Allocator} {l : Ledger} {plan : Contents}
variable {defs : Body.Unit} {graph : Checked} {pc : Nat}
variable (c : Current schema w tbl space base policy pc slots mem cells l)
include c

theorem store (site : w.proc.code[pc]? = some (.step (.store d (.lit i) x) y n))
    (fetch : w.worker.fetch (Vive.C.label pc) = some (.owner (.store d (.lit i) x (Vive.C.label y) no)))
    (h : stores w tbl pc plan d i x y) :
    Moves schema w tbl space base policy alloc graph defs pc slots mem cells l := by
  obtain ⟨owned,arg,sep,lt,next,kept,echo⟩ := h
  obtain ⟨id,data,words,src,val,rep⟩ := retained c.held owned
  obtain ⟨word,rhs,operand⟩ := Holds.word c.held arg
  have a : i.toNat < data.size := rep.physical ▸ lt
  have b : i.toNat < words.size := rep.logical ▸ lt
  let out := Value.owner id (words.set! i.toNat word)
  let block : Vive.C.Mapped.Owners.Buffer := ⟨some id,data.set! i.toNat (some word)⟩
  let after_ := Vive.C.Mapped.Owners.put cells d block
  have raw : runOp policy slots mem (.store d (.lit i) x) = .ok ⟨true,slots.set! d (some out),mem⟩ := by
    have idx : readArg slots (.lit i) = .ok i := rfl
    simp [out,runOp,idx,val,operand,Nat.not_le.mpr b,bind,Except.bind,pure,Except.pure]
  have cRun : Vive.C.Mapped.Owners.Operation.execute .specified alloc l cells (.store d (.lit i) x (Vive.C.label y) no)
      = some (⟨Vive.C.label y,after_⟩,l) := by
    have idx : Body.word cells (.lit i) = some i := rfl
    have arg : Body.word cells x = some word := by simp [Body.word,rhs]
    simp [Vive.C.Mapped.Owners.Operation.execute,idx,fetched src,arg,Nat.not_le.mpr a,block,after_]
  have saved : Rep schema space mem (.owner (plan.store i.toNat)) (some (.owner block)) (some out) :=
    .owner (updated rep lt word)
  have forwards : Echo after_ (last tbl y) := by
    rcases echo with absent | seen
    · rw [absent]; trivial
    rw [seen]
    exact ⟨block,word,fetched (by simp [after_,Vive.C.Mapped.Owners.put,Body.put]),
      by simp [block,Array.set!_eq_setIfInBounds,a],(same sep).trans rhs⟩
  exact advance c site raw rfl (movedOwner fetch cRun) next.1 (by simp)
    (Holds.restrict (Holds.overwrite c.held (room val) saved) next.2) rfl c.paired (c.balance.atNext kept) forwards

end ViveProofs.ABI.Mapped.Owners
