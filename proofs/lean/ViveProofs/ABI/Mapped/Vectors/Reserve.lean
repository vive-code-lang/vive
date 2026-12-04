-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Vectors.Growth

/-! A capacity request leaves the descriptor alone if already sufficient.
A growing allocation either publishes the supplied storage with the
same initialized prefix, or returns without any field writes. -/
namespace ViveProofs.ABI.Mapped.Vectors

open Vive.Core Reference Reference.Machine
open Native.MappedC.Bodies (Context Inventory Key Row emit erase hasWord)
open Native.MappedC.Vectors (Rule gives closes pushes takes)
open Native.MappedC.Owners.Groups (Group)
open Vive.C.Mapped.Body (Cells Space Point Block put)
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


open Reference.Library.WordVector (Buffer)

variable (c : Current g space policy w pc slots ks mem cells cs l)
include c

theorem reserve (site : w.proc.code[pc]? = some (.step (.reserve d x) y n))
    (read : At w pc (.reserve d x (Vive.C.label y) (Vive.C.label n)))
    (live : (d,.vector) ∈ w.row pc) (arg : hasWord (w.row pc) x)
    (dest : gives w pc d y .vector) (fail : w.next n (w.row pc))
    (sync : Needed policy alloc l cells (w.worker.fetch (Vive.C.label pc))) : Progresses c alloc := by
  obtain ⟨b,src⟩ := receive c live
  obtain ⟨count,expr,got⟩ := Holds.wordAt c.held arg
  rw [read] at sync
  have inside : d < slots.size := c.size ▸ dest.1.1
  have funded : b.storage.capacity ≤ l.held := c.paired.held.symm ▸ src.funds inside c.funds
  have held := src.valid.bound
  let a := grow alloc l b.storage count
  let delta := count.toNat-b.storage.capacity
  let book := account l delta a
  let after_ := (Reference.request policy mem delta).2
  have allowed : a.published.isSome = (Reference.request policy mem delta).1 :=
    growth c.paired funded (sync b count src.found expr)
  have acct : Paired book after_ := records c.paired allowed
  have eq : Reference.request policy mem (count.toNat-b.storage.capacity) = (a.published.isSome,after_) := by rw [allowed]
  have same : after_.regions = mem.regions := regions policy mem _
  have present := src.live
  change liveAt slots d = .ok (.buffer b.storage.capacity (b.values.map Value.word)) at present
  have call_ : Library.specified.reserve (provider alloc l (count.toNat-b.storage.capacity)) b.storage count = some a := by
    unfold Library.specified
    simp only [held,↓reduceIte]
    rfl
  by_cases enough : count.toNat ≤ b.storage.capacity
  · have raw : runOp policy slots mem (.reserve d x) = .ok ⟨true,slots,mem⟩ := by
      simp [runOp,present,Value.growth,got,enough,bind,Except.bind,pure,Except.pure]
    apply next (dst := y) c read site raw rfl _ dest.2 rfl (Vive.C.Mapped.Body.Same.refl w.worker cells)
      (Holds.restrict c.held (keep live)) rfl c.paired
    rw [Nat.sub_eq_zero_of_le enough] at call_
    simp [Vive.C.Mapped.Vectors.Operation.execute,src.found,expr,call_,a,grow,plan,enough,account,Nat.sub_eq_zero_of_le enough]
  cases h : a.published with
  | none =>
    have raw : runOp policy slots mem (.reserve d x) = .ok ⟨false,slots,after_⟩ := by
      simp [runOp,present,Value.growth,got,enough,bind,Except.bind,pure,Except.pure,eq,h]
    apply next (dst := n) c read site raw rfl _ fail rfl (Vive.C.Mapped.Body.Same.refl w.worker cells) c.held same acct
    simp [Vive.C.Mapped.Vectors.Operation.execute,src.found,expr,call_,book,delta,h]
  | some s =>
    obtain ⟨valid,cap,request_⟩ := received src.valid (Nat.lt_of_not_ge enough) h
    change a.request.isSome = true at request_
    have raw : runOp policy slots mem (.reserve d x) =
        .ok ⟨true,slots.set! d (some (logical {b with storage := s})),after_⟩ := by
      simp [runOp,present,Value.growth,got,enough,bind,Except.bind,pure,Except.pure,eq,h,logical,words,
        Buffer.owner,Buffer.data,cap]
    have put_ : Holds _ _ _ _ _ _ := Holds.overwrite c.held inside (represented valid)
    apply next (dst := y) c read site raw rfl _ dest.2 (by simp) (kept read) put_ same acct
    simp [Vive.C.Mapped.Owners.Operation.destination,Vive.C.Mapped.Vectors.Operation.destination,
      Vive.C.Mapped.Vectors.Operation.execute,src.found,expr,call_,book,delta,h,request_]

end ViveProofs.ABI.Mapped.Vectors
