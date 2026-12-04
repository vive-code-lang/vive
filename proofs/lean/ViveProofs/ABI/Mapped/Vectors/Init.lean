-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Vectors.Frame
import ViveProofs.ABI.Mapped.Vectors.Allocation

/-! Reach the same successor after either outcome of a parsed vector
reservation, with the exact live element count and allocation budget. -/
namespace ViveProofs.ABI.Mapped.Vectors

open Vive.Core Reference Reference.Machine
open Native.MappedC.Bodies (Context Inventory Key Row emit erase hasWord)
open Native.MappedC.Vectors (Rule gives)
open Native.MappedC.Owners.Groups (Group)
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Ledger Allocator)
open Vive.C.Mapped.Vectors (Dense Library provider account)
open Vive.C.Resources (Storage)
open Vive.C.Resources.Growth (plan vacant)
open ViveProofs.ABI.Mapped.Owners (Paired Needed step atLabel transport)
open ViveProofs.ABI.Mapped.Owners.Groups (Current Progress kept advance)
open Bodies (Rep Holds)

variable {u : Inventory} {key : Key} {g : Group u key} {w : Context}
variable {space : Space} {policy : RunPolicy} {alloc : Allocator} {pc : Nat}
variable {slots : Slots} {mem : Memory} {cells : Cells} {l : Ledger}
variable {ks : List Continuation} {cs : List Vive.C.Mapped.Body.Saved}

variable (c : Current g space policy w pc slots ks mem cells cs l)
include c

theorem init (site : w.proc.code[pc]? = some (.step (.init d x) y n))
    (read : At w pc (.init d x (Vive.C.label y) (Vive.C.label n)))
    (arg : hasWord (w.row pc) x) (dest : gives w pc d y .vector) (fail : w.next n (w.row pc))
    (sync : Needed policy alloc l cells (w.worker.fetch (Vive.C.label pc))) : Progresses c alloc := by
  obtain ⟨count,expr,got⟩ := Holds.wordAt c.held arg
  rw [read] at sync
  let a := plan (provider alloc l count.toNat) vacant count 8
  let book := account l count.toNat a
  let after_ := (Reference.request policy mem count.toNat).2
  have allowed : a.published.isSome = (Reference.request policy mem count.toNat).1 :=
    status c.paired (sync count expr)
  have acct : Paired book after_ := records c.paired allowed
  have eq : Reference.request policy mem count.toNat = (a.published.isSome,after_) := by rw [allowed]
  have same : after_.regions = mem.regions := regions policy mem _
  cases h : a.published with
  | none =>
    have raw : runOp policy slots mem (.init d x) = .ok ⟨false,slots,after_⟩ := by
      simp [runOp,got,bind,Except.bind,pure,Except.pure,eq,h]
    apply next (dst := n) c read site raw rfl _ fail rfl (Vive.C.Mapped.Body.Same.refl w.worker cells) c.held same acct
    simp [Vive.C.Mapped.Owners.Operation.destination,Vive.C.Mapped.Vectors.Operation.destination,Vive.C.Mapped.Vectors.Operation.execute,Library.specified,expr,book,a,h]
  | some s =>
    obtain ⟨valid,cap⟩ := created h
    have raw : runOp policy slots mem (.init d x) = .ok ⟨true,slots.set! d (some (logical ⟨s,#[]⟩)),after_⟩ := by
      simp [runOp,got,bind,Except.bind,pure,Except.pure,eq,h,logical,words,
        Reference.Library.WordVector.Buffer.owner,Reference.Library.WordVector.Buffer.data,cap]
    have inside : d < slots.size := c.size ▸ dest.1.1
    have has : Holds _ _ _ _ _ _ := Holds.overwrite c.held inside (represented valid)
    apply next (dst := y) c read site raw rfl _ dest.2 (by simp) (kept read) has same acct
    simp [Vive.C.Mapped.Owners.Operation.destination,Vive.C.Mapped.Vectors.Operation.destination,Vive.C.Mapped.Vectors.Operation.execute,Library.specified,expr,book,a,h]

end ViveProofs.ABI.Mapped.Vectors
