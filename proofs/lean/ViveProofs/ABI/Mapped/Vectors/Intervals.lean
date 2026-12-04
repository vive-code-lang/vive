-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Vectors.Frame
import Vive.C.Resources.Transfer.Elements

/-! Read the interval operands from their worker slots and connect
the native byte transfer to the Core word-array operation. -/
namespace ViveProofs.ABI.Mapped.Vectors.Intervals

open Vive.Core Reference
open Native.MappedC.Vectors (available)
open Vive.C.Mapped.Body (Cells)
open Vive.C.Mapped.Vectors (Dense Range)
open Vive.C.Resources (Storage)
open Vive.C.Resources.Transfer (Input Effect plan)
open Bodies (Holds)

structure Operands (s : Slots) (range : Range) (i : Input) : Prop where
  first : readArg s range.first = .ok i.first
  stop : readArg s range.stop = .ok i.stop
  dest : readArg s (range.dest.getD (.lit 0)) = .ok i.dest

theorem operands (held : Holds schema space mem row cells slots) (reads : available row r) (b : Dense) :
    ∃ i, r.input cells b.storage = some i ∧ i.storage = b.storage ∧ Operands slots r i := by
  obtain ⟨first,a,x⟩ := Holds.wordAt held reads.1
  obtain ⟨stop,q,y⟩ := Holds.wordAt held reads.2.1
  obtain ⟨dest,c,z⟩ := Holds.wordAt held reads.2.2
  exact ⟨⟨first,stop,dest,b.storage⟩,by simp [Range.input,a,q,c],rfl,x,y,z⟩

theorem valid {b : Dense} (ok : b.Valid) (same : i.storage = b.storage) (hit : plan m i 8 = some e) :
    (b.updated e).Valid := by
  have limits : Vive.C.Resources.Transfer.Valid i := by rw [Vive.C.Resources.Transfer.Valid,same]; exact ⟨ok.capacity,ok.bound⟩
  have size : b.values.size = i.storage.len := by rw [same,ok.count]
  have len := Vive.C.Resources.Transfer.size_eq size hit
  have bound := Vive.C.Resources.Transfer.limited limits hit
  rw [same] at bound
  exact ⟨ok.phase,len.symm,bound,ok.extent,ok.backed⟩

private theorem effect (got : Received cells slots d b) (args : Operands slots range i) (held : i.storage = b.storage) :
    runOp policy slots mem (Native.MappedC.Vectors.within d range) =
      match Vive.C.Resources.Transfer.within range.mode i (b.values.map Value.word) with
      | none => .ok ⟨false,slots,mem⟩
      | some values => .ok ⟨true,slots.set! d (some (.buffer b.storage.capacity values)),mem⟩ := by
  obtain ⟨f,s,t⟩ := args
  cases h : range.dest
  · simp only [Native.MappedC.Vectors.within,Range.mode,h,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
      Vive.C.Resources.Transfer.within,held,runOp,got.read,f,s,bind,Except.bind,pure,Except.pure]
    cases IndexedBuffer.extendWithin .. <;> rfl
  · rename_i dest
    rw [h] at t
    change readArg slots dest = .ok i.dest at t
    simp only [Native.MappedC.Vectors.within,Range.mode,h,Option.isSome_some,↓reduceIte,
      Vive.C.Resources.Transfer.within,runOp,got.read,f,s,t,bind,Except.bind,pure,Except.pure]
    cases IndexedBuffer.copyWithin .. <;> rfl

theorem reference (got : Received cells slots d b) (args : Operands slots range i) (held : i.storage = b.storage) :
    runOp policy slots mem (Native.MappedC.Vectors.within d range) =
      match plan range.mode i 8 with
      | none => .ok ⟨false,slots,mem⟩
      | some section_ => .ok ⟨true,slots.set! d (some (logical (b.updated section_))),mem⟩ := by
  have size : b.values.size = i.storage.len := by rw [held,got.valid.count]
  rw [effect got args held,Vive.C.Resources.Transfer.maps,←Vive.C.Resources.Transfer.values size]
  cases plan range.mode i 8 <;> rfl

end ViveProofs.ABI.Mapped.Vectors.Intervals
