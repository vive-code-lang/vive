-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Loop

/-! A direct path bypasses the worker calls. Its stores either
    preserve the representation in a single disjoint copy or
    convert the byte order of each element in turn. -/
namespace Vive.C.Views.Mapping

def Plan.memcpy (p : Plan) := p.faster.any fun f => f.op matches .memcpy

def Shortcut.test (op : Shortcut) (x : UInt64) :=
  match op with
  | .lane width _ => (x &&& 7) == 0 && x.toNat < width * 8
  | _ => x == 0

def Faster.enabled (f : Faster) (vars : Vars) (s : Slots) : Option Bool :=
  match f.guardWord with
  | none => some true
  | some key => (Copy.word vars s key).map f.op.test

def Plan.path? (p : Plan) (vars : Vars) (s : Slots) : Option (Option Faster) := do
  let some fast := p.faster | return none
  return if ← fast.enabled vars s then some fast else none

def Plan.fields (p : Plan) (host : ByteIO.Host) (j : Job) (i : Nat) (m : Heap) : Nat → Option Heap
  | 0 => some m
  | n+1 => do
    let value ← p.load host j m i
    let next ← p.save host j m i value
    p.fields host j (i+1) next n

def position (width : Nat) (reverse : Bool) (shift : UInt64) :=
  let k := (shift >>> 3).toNat
  if reverse then width-1-k else k

def Job.pick (j : Job) (width slot i : Nat) (m : Heap) : Nat → Option Heap
  | 0 => some m
  | n+1 => do
    let b ← j.input.load? m (i*width+slot).toUInt64
    let heap ← j.output.store? m i.toUInt64 b
    j.pick width slot (i+1) heap n

def Shortcut.perform (op : Shortcut) (p : Plan) (host : ByteIO.Host) (j : Job) (m : Heap) : Option Heap :=
  match op with
  | .memcpy => if j.toJob.disjoint then (j.toJob.copy m).map (·.heap) else none
  | .direct left right => {p with source := left,target := right}.fields host j 0 m (j.size p)
  | .lane width rev => j.cap.bind fun shift => j.pick width (position width rev shift) 0 m (j.size p)

def Method.cost (f : Method find w p) (j : Job) (r : Route) :=
  4*p.target.bytes+1+r.limit.steps+(f.apply 0 j.cap).steps+(p.call+1)

def Method.direct (f : Method find w p) (host : ByteIO.Host) (j : Job) (r : Route) (op : Shortcut) (m : Heap) : Timed (Bool × Payload) :=
  ⟨(j.size p)*(f.cost j r)+3,(op.perform p host j m).map fun heap => (true,⟨heap,none⟩)⟩

end Vive.C.Views.Mapping
