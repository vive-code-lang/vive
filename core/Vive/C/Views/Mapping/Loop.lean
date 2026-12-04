-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Job
import Vive.C.Views.Mapping.Method

/-! Read each packed element in the byte order selected by the
    preprocessor, invoke the actual helper, check its result and
    store it in the requested output layout. A failed call or range
    test leaves the previous elements in memory. Charge the labels
    of the expanded traversal to each iteration. -/
namespace Vive.C.Views.Mapping

structure Payload where
  heap : Heap
  last : Option Reply

def Timed.charge (fee : Nat) (t : Timed α) : Timed α := {t with steps := t.steps + fee}
def Timed.bind (t : Timed α) (f : α → Timed β) : Timed β :=
  match t.result with
  | none => ⟨t.steps,none⟩
  | some a => (f a).charge t.steps

def fits (limit : Option UInt64) (value : UInt64) := limit.all (value ≤ ·)

def Plan.load (p : Plan) (host : ByteIO.Host) (j : Job) (m : Heap) (i : Nat) :=
  Packed.load host j.input m (i*p.guard_.iw).toUInt64 0 p.source

def Plan.save (p : Plan) (host : ByteIO.Host) (j : Job) (m : Heap) (i : Nat) (x : UInt64) :=
  Packed.store host j.output m (i*p.guard_.ow).toUInt64 0 p.target x

def Plan.commit (p : Plan) (host : ByteIO.Host) (j : Job) (m : Heap) (i : Nat)
    (limit : Nat) (v : Reply) : Timed (Bool × Payload) :=
  if !v.ok then ⟨0,some (false,⟨m,some v⟩)⟩
  else if fits p.binding.maximum v.value then
    ⟨4*p.target.bytes+1+limit,(p.save host j m i v.value).map fun h => (true,⟨h,some v⟩)⟩
  else ⟨limit,some (false,⟨m,some v⟩)⟩

def Method.element {p : Plan} (f : Method find w p) (host : ByteIO.Host) (j : Job) (m : Heap)
    (i limit : Nat) : Timed (Bool × Payload) :=
  match p.load host j m i with
  | none => .invalid
  | some x => ((f.apply x j.cap).bind (p.commit host j m i limit)).charge (p.call+1)

def Method.walk (f : Method find w p) (host : ByteIO.Host) (j : Job) (limit i : Nat) :
    Nat → Payload → Timed (Bool × Payload)
  | 0,st => ⟨3,some (true,st)⟩
  | n+1,st => (f.element host j st.heap i limit).bind fun (ok,next) =>
    if ok then f.walk host j limit (i+1) n next else ⟨1,some (false,next)⟩

end Vive.C.Views.Mapping
