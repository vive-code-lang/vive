-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Vectors.Frame

/-! Exchange between a vector and a scalar slot, or between two
vector positions. Bounds cover the original value and both writes,
including the case where the two positions coincide. -/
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


open Vive.C.Mapped.Vectors (edit)
open Reference.Library.WordVector (Buffer)

private theorem changed {b : Dense} (ok : b.Valid) {xs : Array UInt64} (same : xs.size = b.values.size) :
    ({b with values := xs} : Dense).Valid :=
  ⟨ok.phase,ok.count.trans same.symm,ok.capacity,ok.extent,ok.backed⟩

variable (c : Current g space policy w pc slots ks mem cells cs l)
include c

theorem exchange (site : w.proc.code[pc]? = some (.step (.exchange i x d) y n))
    (read : At w pc (.exchange i x (.slot d) (Vive.C.label y) (Vive.C.label n)))
    (at_ : hasWord (w.row pc) x) (item : (d,.word) ∈ w.row pc) (dest : takes w pc i d y)
    (fail : w.next n (w.row pc)) : Progresses c alloc := by
  obtain ⟨src,vec,word,edge⟩ := dest
  obtain ⟨b,got⟩ := receive c src
  obtain ⟨k,phys,idx⟩ := Holds.wordAt c.held at_
  obtain ⟨_,_,physical,logical_,rep⟩ := Holds.get c.held item
  have root := got.live
  change liveAt slots i = .ok (.buffer b.storage.capacity (b.values.map Value.word)) at root
  have raw := exchange_buffer_at (mem := mem) (policy := policy) root idx logical_
  by_cases h : k.toNat < b.values.size
  case neg =>
    simp only [IndexedBuffer.exchange,Array.size_map,h,↓reduceDIte] at raw
    apply refusal c read site raw _ fail
    simp [Vive.C.Mapped.Vectors.Operation.execute,edit,got.found,phys,got.valid.count,h]
  cases rep with
  | @word v =>
    have arg : Vive.C.Mapped.Body.word cells (.reg d) = some v := by
      simp [Vive.C.Mapped.Body.word,Vive.C.Mapped.Body.value,physical]
    let prev := b.values[k.toNat]
    let data := b.values.set k.toNat v
    let next_ := {b with values := data}
    have valid : next_.Valid := changed got.valid (by simp [data])
    have vi : i < slots.size := c.size ▸ vec.1
    have wi : d < slots.size := c.size ▸ word.1
    have allowed : runOp policy slots mem (.exchange i x d) =
        .ok ⟨true,(slots.set! i (some (logical next_))).set! d (some (.word prev)),mem⟩ := by
      simp [raw,IndexedBuffer.exchange,h,logical,next_,data,prev,words,Buffer.owner,Buffer.data,Array.map_set]
    have held : Holds _ _ _ _ _ _ := Holds.overwrite c.held vi (represented valid)
    have ok : Holds _ _ _ _ _ _ := Holds.overwrite (i := d) held (by simpa) (Rep.word (n := prev))
    apply next (dst := y) c read site allowed rfl _ edge (by simp) ((kept read).trans (second read rfl _)) ok rfl c.paired
    simp [Vive.C.Mapped.Vectors.Operation.execute,edit,Vive.C.Mapped.Vectors.exchange,
      Vive.C.Mapped.Owners.Operation.destination,Vive.C.Mapped.Vectors.Operation.destination,
      got.found,got.valid.count,phys,arg,h,next_,data,prev]

theorem swap (site : w.proc.code[pc]? = some (.step (.swap i x j) y n))
    (read : At w pc (.exchange i x (.cell j) (Vive.C.label y) (Vive.C.label n)))
    (live : (i,.vector) ∈ w.row pc) (left : hasWord (w.row pc) x) (right : hasWord (w.row pc) j)
    (dest : gives w pc i y .vector) (fail : w.next n (w.row pc)) : Progresses c alloc := by
  obtain ⟨b,got⟩ := receive c live
  obtain ⟨k,phys,idx⟩ := Holds.wordAt c.held left
  obtain ⟨q,phys',idx'⟩ := Holds.wordAt c.held right
  have root := got.live
  change liveAt slots i = .ok (.buffer b.storage.capacity (b.values.map Value.word)) at root
  have raw := swap_buffer_at (mem := mem) (policy := policy) root idx idx'
  by_cases h : k.toNat < b.values.size
  case neg =>
    simp only [IndexedBuffer.swap,Array.size_map,h,↓reduceDIte] at raw
    apply refusal c read site raw _ fail
    simp [Vive.C.Mapped.Vectors.Operation.execute,edit,got.found,phys,got.valid.count,h]
  by_cases h' : q.toNat < b.values.size
  case neg =>
    simp only [IndexedBuffer.swap,Array.size_map,h,h',↓reduceDIte] at raw
    apply refusal c read site raw _ fail
    simp [Vive.C.Mapped.Vectors.Operation.execute,edit,got.found,phys,phys',got.valid.count,h,h']
  let data := b.values.swap k.toNat q.toNat
  let next_ := {b with values := data}
  have valid : next_.Valid := changed got.valid (by simp [data])
  have vi : i < slots.size := c.size ▸ dest.1.1
  have allowed : runOp policy slots mem (.swap i x j) = .ok ⟨true,slots.set! i (some (logical next_)),mem⟩ := by
    simp [raw,IndexedBuffer.swap,h,h',logical,next_,data,words,Buffer.owner,Buffer.data,Array.swap,Array.map_set]
  have held : Holds _ _ _ _ _ _ := Holds.overwrite c.held vi (represented valid)
  apply next (dst := y) c read site allowed rfl _ dest.2 (by simp) (kept read) held rfl c.paired
  simp [Vive.C.Mapped.Vectors.Operation.execute,edit,Vive.C.Mapped.Vectors.swap,
    Vive.C.Mapped.Owners.Operation.destination,Vive.C.Mapped.Vectors.Operation.destination,
    got.found,got.valid.count,phys,phys',h,h',next_,data]

end ViveProofs.ABI.Mapped.Vectors
