-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Vectors.Frame

/-! A put initializes the next spare cell and consumes the live input.
A take reads the last initialized cell, decrements the descriptor
length and publishes the item to its destination. -/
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

theorem second (read : At w pc (.take i d y n)) (v : Vive.C.Mapped.Body.Datum) :
    Vive.C.Mapped.Body.Same w.worker cells (put cells d v) := by
  intro j fixed
  have extra := (Bool.and_eq_true_iff.mp (Vive.C.Mapped.Body.preserved read fixed)).2
  have ne : j ≠ d := by simpa [Vive.C.Mapped.Owners.Operation.second] using extra
  simp [Vive.C.Mapped.Body.put,ne]

variable (c : Current g space policy w pc slots ks mem cells cs l)
include c

theorem push (site : w.proc.code[pc]? = some (.step (.put i d) y n))
    (read : At w pc (.put i d (Vive.C.label y) (some (Vive.C.label n))))
    (ok : pushes w pc i d y) (fail : w.next n (w.row pc)) : Progresses c alloc := by
  obtain ⟨src,elem,valid,edge⟩ := ok
  obtain ⟨b,got⟩ := receive c src
  have len := got.valid.count
  by_cases full : b.values.size ≥ b.storage.capacity
  · apply refusal c read site _ _ fail
    · simp [runOp,got.read,full,bind,Except.bind,pure,Except.pure]
    · simp [Vive.C.Mapped.Owners.Operation.destination,Vive.C.Mapped.Vectors.Operation.destination,Vive.C.Mapped.Vectors.Operation.execute,got.found,len,full]
  obtain ⟨_,_,found,seen,rep⟩ := Holds.get c.held elem
  cases rep with
  | @word x =>
    have inside : i < slots.size := c.size ▸ valid.1
    have arg : Vive.C.Mapped.Body.word cells (.reg d) = some x := by
      simp [Vive.C.Mapped.Body.word,Vive.C.Mapped.Body.value,found]
    have live : (b.push x).Valid := got.valid.push (by omega)
    have raw : runOp policy slots mem (.put i d) =
        .ok ⟨true,(slots.set! d none).set! i (some (logical (b.push x))),mem⟩ := by
      simp [runOp,got.read,seen,full,bind,Except.bind,pure,Except.pure,logical,words,Buffer.owner,Buffer.data,Dense.push]
    have has : Holds _ _ _ _ _ _ := Holds.overwrite (i := i) (Holds.lost (i := d) c.held none) (by simpa) (represented live)
    apply next (dst := y) c read site raw rfl _ edge (by simp) (kept read) has rfl c.paired
    simp [Vive.C.Mapped.Owners.Operation.destination,Vive.C.Mapped.Vectors.Operation.destination,Vive.C.Mapped.Vectors.Operation.execute,got.found,len,full,arg]

theorem pop (site : w.proc.code[pc]? = some (.step (.take i d) y n))
    (read : At w pc (.take i d (Vive.C.label y) (some (Vive.C.label n))))
    (ok : takes w pc i d y) (fail : w.next n (w.row pc)) : Progresses c alloc := by
  obtain ⟨src,valid,dst,edge⟩ := ok
  obtain ⟨b,got⟩ := receive c src
  have len := got.valid.count
  by_cases empty : b.values.size = 0
  · have none_ := Array.size_eq_zero_iff.mp empty
    apply refusal c read site _ _ fail
    · simp [runOp,got.read,none_,bind,Except.bind,pure,Except.pure]
    · simp [Vive.C.Mapped.Owners.Operation.destination,Vive.C.Mapped.Vectors.Operation.destination,Vive.C.Mapped.Vectors.Operation.execute,got.found,len,empty]
  have inside : b.values.size-1 < b.values.size := by omega
  let x := b.values[b.values.size-1]
  have value : b.values[b.values.size-1]? = some x := Array.getElem?_eq_getElem inside
  have last : (b.values.map Value.word).back? = some (.word x) := by simp [Array.back?,value]
  have raw : runOp policy slots mem (.take i d) =
      .ok ⟨true,(slots.set! i (some (logical b.pop))).set! d (some (.word x)),mem⟩ := by
    simp [runOp,got.read,last,bind,Except.bind,pure,Except.pure,logical,words,Buffer.owner,Buffer.data,Dense.pop,Array.map_pop]
  have pos : d < slots.size := c.size ▸ dst.1
  have iw : i < slots.size := c.size ▸ valid.1
  have held : Holds _ _ _ _ _ _ := Holds.overwrite c.held iw (represented got.valid.pop)
  have has : Holds _ _ _ _ _ _ := Holds.overwrite (i := d) held (by simpa) (Rep.word (n := x))
  apply next (dst := y) c read site raw rfl _ edge (by simp) ((kept read).trans (second read _)) has rfl c.paired
  simp [Vive.C.Mapped.Owners.Operation.destination,Vive.C.Mapped.Vectors.Operation.destination,Vive.C.Mapped.Vectors.Operation.execute,got.found,len,empty,value]

end ViveProofs.ABI.Mapped.Vectors
