-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Loop

/-! A direct path bypasses the worker calls. Its stores either
    preserve the representation in a single disjoint copy or
    convert the byte order of each element in turn. -/
namespace Vive.C.Views.Mapping

def Plan.memcpy (p : Plan) := p.faster.any fun f => f.op matches .memcpy

def Faster.enabled (f : Faster) (vars : Vars) (s : Slots) : Option Bool :=
  match f.whenZero with
  | none => some true
  | some key => (Copy.word vars s key).map (· == 0)

def Plan.path? (p : Plan) (vars : Vars) (s : Slots) : Option (Option Faster) := do
  let some fast := p.faster | return none
  return if ← fast.enabled vars s then some fast else none

def Plan.fields (p : Plan) (host : ByteIO.Host) (j : Job) (i : Nat) (m : Heap) : Nat → Option Heap
  | 0 => some m
  | n+1 => do
    let value ← p.load host j m i
    let next ← p.save host j m i value
    p.fields host j (i+1) next n

def Shortcut.perform (op : Shortcut) (p : Plan) (host : ByteIO.Host) (j : Job) (m : Heap) : Option Heap :=
  match op with
  | .memcpy => if j.toJob.disjoint then (j.toJob.copy m).map (·.heap) else none
  | .direct left right => {p with source := left,target := right}.fields host j 0 m (j.size p)

def Method.cost (f : Method find w p) (j : Job) (r : Route) :=
  4*p.target.bytes+1+r.limit.steps+(f.apply 0 j.cap).steps+(p.call+1)

def Method.direct (f : Method find w p) (host : ByteIO.Host) (j : Job) (r : Route) (op : Shortcut) (m : Heap) : Timed (Bool × Payload) :=
  ⟨(j.size p)*(f.cost j r)+3,(op.perform p host j m).map fun heap => (true,⟨heap,none⟩)⟩

end Vive.C.Views.Mapping
