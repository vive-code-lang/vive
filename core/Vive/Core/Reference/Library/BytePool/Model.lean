-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Contract

/-! A pool stores each spelling in a byte arena. The row at its ordinal
    retains the offset, size and associated value. -/
namespace Vive.Core.Reference.Library.BytePool
open Machine

structure Entry where
  start : UInt64
  size : UInt64
  payload : Value

def Entry.record (e : Entry) := Value.record [.word e.start,.word e.size,e.payload]

structure Pool where
  bytes : Array UInt8
  entries : Array Entry
  byteCap : Nat
  rowCap : Nat

namespace Pool
def data (p : Pool) := Value.buffer p.byteCap (p.bytes.map Value.octet)
def rows (p : Pool) := Value.buffer p.rowCap (p.entries.map Entry.record)
def record (p : Pool) := Value.record [p.data,p.rows]
def spelling (p : Pool) (e : Entry) : Option Value :=
  let lo := e.start.toNat
  let hi := lo + e.size.toNat
  if hi≤p.bytes.size then some (.slice (p.bytes.map Value.octet) lo hi) else none

theorem length (p : Pool) (h : liveAt s i=.ok (.reference p.rows)) :
    readLength s i=.ok p.entries.size := by
  rw [readLength,h];change Except.ok (p.entries.map Entry.record).size=_
  rw [Array.size_map]

theorem borrow (p : Pool) (h : liveAt s i=.ok (.reference p.rows)) (idx : readArg s a=.ok k) :
    runOp pol s m (.borrowCell dst i a)=.ok (match p.entries[k.toNat]? with
      | none => ⟨false,s,m⟩
      | some e => ⟨true,s.set! dst (some (.reference e.record)),m⟩) := by
  simp only [runOp,idx,h,rows,Array.getElem?_map,bind,Except.bind,pure,Except.pure]
  cases p.entries[k.toNat]? <;> rfl

theorem openKey (p : Pool) (e : Entry) (h : liveAt s i=.ok (.reference p.data))
    (lo : readArg s a=.ok e.start) (size : readArg s b=.ok e.size) :
    runOp pol s m (.openSlice dst i a b)=.ok (match p.spelling e with
      | none => ⟨false,s,m⟩
      | some v => ⟨true,s.set! dst (some v),m⟩) := by
  simp only [runOp,projectWindow,Value.elements,Value.liveCells?,h,data,lo,size,
    bind,Except.bind,pure,Except.pure,spelling,Span.project]
  by_cases ok : e.start.toNat+e.size.toNat≤p.bytes.size <;> simp [ok,Array.toSubarray,Subarray.size]

end Pool

structure Request where
  pool : Pool
  index : Value
  id : UInt64
  mem : Memory
  policy : RunPolicy

def Request.record (r : Request) (table : Bool) :=
  if table then Value.record [r.index,r.pool.record] else r.pool.record
def Request.input (r : Request) (table : Bool) := some (.reference (r.record table) : Value)
def Request.row (r : Request) := r.pool.entries[r.id.toNat]?

namespace Length
def args (t : Bool) (r : Request) (x : Option Value) := #[r.input t,x]
def spec (t : Bool) (r : Request) : Adapter.Call :=
  ⟨args t r none,r.mem,r.policy,0,true,args t r (word r.pool.entries.size.toUInt64),r.mem⟩
end Length

namespace Finish
def spec (r : Request) : Adapter.Call :=
  ⟨#[some (r.record true),none],r.mem,r.policy,0,true,#[none,some r.pool.record],release r.index r.mem⟩
end Finish

namespace Key
def args (r : Request) (v : Option Value) := #[r.input false,word r.id,v]
def result (r : Request) := r.row.bind r.pool.spelling
def spec (r : Request) : Adapter.Call :=
  ⟨args r none,r.mem,r.policy,0,(result r).isSome,args r (result r),r.mem⟩
end Key

namespace Payload
def args (r : Request) (v : Option Value) := #[r.input false,word r.id,v]
def result (r : Request) := r.row.map (fun e => Value.reference e.payload)
def spec (r : Request) : Adapter.Call :=
  ⟨args r none,r.mem,r.policy,0,(result r).isSome,args r (result r),r.mem⟩
end Payload

namespace Pair
def args (t : Bool) (r : Request) (v : Option (Value × Value)) :=
  #[r.input t,word r.id,v.map Prod.fst,v.map Prod.snd]
def selected (r : Request) (e : Entry) :=
  (r.pool.spelling e).map (fun k => (k,Value.reference e.payload))
def result (r : Request) := r.row.bind (selected r)
def spec (t : Bool) (r : Request) : Adapter.Call :=
  ⟨args t r none,r.mem,r.policy,0,(result r).isSome,args t r (result r),r.mem⟩
end Pair

end Vive.Core.Reference.Library.BytePool
