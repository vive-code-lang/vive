-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Query
import Vive.Core.Reference.Library.UTF8.Views.Plan
import Vive.Core.Reference.Library.Collection.Laws.Sequence
import Vive.Core.Reference.FrameOccupancy.Ready.Materialization

/-! The string owns an octet buffer. Projecting the initialized
    slice gives an immutable byte view of exactly those octets. -/
namespace Vive.Core.Reference.Library.PackedKey.TextView
open Collection UTF8.Views
structure StringBytes where
  bytes : Array UInt8
  sized : bytes.size<UInt64.size
  capacity : UInt64
  physical : Nat
  mem : Memory
  policy : RunPolicy

namespace StringBytes
variable (x : StringBytes)
def source : Collection.Input :=
  let r : Collection.Input := {scalar:=fun _=>x.capacity,policy:=x.policy,mem:=x.mem}
  r.bind Plan.bytes (x.physical,Octets.buffer x.bytes)
def owner := value x.source Plan.string
def slice := Value.slice (x.bytes.map Value.octet) 0 x.bytes.size
def view : ByteView := ⟨.immutable x.bytes,0,x.bytes.size⟩
def query : Query := ⟨x.view,x.mem,x.policy,x.sized,.inr ⟨trivial,by
  change 0+x.bytes.size≤x.bytes.size;omega,rfl⟩⟩
theorem octet (h : i<x.bytes.size) : x.query.data i=x.bytes[i]! := by
  unfold UTF8.Request.data Bytes.byte query view
  rw [ByteRegion.get_immutable,Nat.zero_add]
  rw [getElem!_pos (ByteArray.mk x.bytes) i h,getElem!_pos x.bytes i h];rfl

private theorem width : Plan.bytes.len x.source=x.bytes.size := by
  change Store.len (x.source.store Plan.bytes)=_
  simp [source,Collection.Input.bound,Store.len,Plan.bytes,Octets.buffer]
private theorem window : Laws.descriptor Plan.bytes x.source 0 x.bytes.size=x.slice := by
  unfold Laws.descriptor Source.view
  simp only [source,Collection.Input.bound]
  simp [Store.range,Plan.bytes,Octets.buffer,slice,Array.toSubarray]

theorem asBytes : Plan.data.spec x.source=
    ⟨#[some (.reference x.owner),none],x.mem,x.policy,0,true,#[some (.reference x.owner),some x.slice],x.mem⟩ := by
  have size : Plan.bytes.len x.source < 2^64 := by rw [width];exact x.sized
  have n : index x.source (Plan.length_ .string)=Plan.bytes.len x.source := Laws.atLength _ _ size
  have d : Laws.dense Plan.bytes := rfl
  unfold Plan.data Plan.window
  rw [Laws.read]
  simp only [Sequence.openAt,Adapter.Diagram.eval,yes,no,Laws.range,Laws.atZero,Nat.zero_add,
    n,Laws.length x.source d,Nat.le_refl,decide_true,↓reduceIte,Option.map_some,List.map_cons,List.map_nil,
    Laws.partValue,width,window]
  change Laws.observed x.source [Plan.holder .string] 1 (some [value x.source (part Plan.bytes 0 (Plan.length_ .string))])=_
  rw [Laws.partValue,Laws.atZero,n,width,Nat.zero_add,window];rfl

theorem shared : sharedOctets x.slice=.ok x.view := by
  let data := x.bytes.map Value.octet
  have typed : ∀ item∈data,FrameOccupancy.Composition.Shaped [] .octet item := by
    intro q h
    obtain ⟨i,_,rfl⟩ := Array.mem_map.mp h
    exact .octet
  have sz : data.size=x.bytes.size := Array.size_map
  obtain ⟨raw,run,same⟩ := FrameOccupancy.Composition.sharedOctets_exact
    (v:=Value.slice data 0 data.size) (rs:=[]) .slice (by simpa [Array.toSubarray] using typed)
  have eq : raw.data.map Value.octet=x.bytes.map Value.octet := by
    simpa [IndexedBuffer.materialize,Array.toSubarray] using same
  have original : raw.data=x.bytes := by
    have := congrArg (fun arr : Array Value => arr.map Octets.byte) eq
    simpa [Array.map_map,Function.comp_def,Octets.byte] using this
  change sharedOctets (Value.slice data 0 x.bytes.size)=.ok ⟨.immutable x.bytes,0,x.bytes.size⟩
  simpa [sz,ByteArray.size,original] using run
end StringBytes
end Vive.Core.Reference.Library.PackedKey.TextView
