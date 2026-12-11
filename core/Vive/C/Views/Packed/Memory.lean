-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Packed
import Vive.C.Views.Worker.Variables

/-! A packed transfer accesses ordinary bytes at the staged index.
    The optional displacement and shift describe a narrowed read. -/
namespace Vive.C.Views.Packed
open Core (ByteLayout)

def portable : ByteIO.Host := ⟨none,false⟩

private def integer (n : UInt64) : Scalar.Cell := ⟨.u64,some n.toNat,false⟩

def locals (outer : Scalar.Lookup) (i : UInt64) (v : Option UInt64) : Scalar.Lookup
  | .temp 0 => some (integer i)
  | .temp 1 => v.map integer
  | p => outer p

def arg (t : Packed) (get : Scalar.Lookup) (offset : UInt64) : Option (Option UInt64) :=
  match t.action with
  | .load _ => some none
  | .store x => (value (locals get offset none) x).map some

def failure (check : Option (Scalar.Expr × String)) (get : Scalar.Lookup) : Option (Option String) :=
  match check with
  | none => some none
  | some (cond_,label) => (test get cond_).map fun rejected => if rejected then some label else none

def position (d : Descriptor) (heap : Heap) (i : UInt64) (skip : Nat) (l : ByteLayout) : Option Location := do
  let p := (← d.at? i).plus skip
  guard (p.region < heap.size && p.offset + l.bytes ≤ heap[p.region]!.size)
  return p

def load (profile : ByteIO.Host) (d : Descriptor) (heap : Heap) (i : UInt64) (skip : Nat) (l : ByteLayout) : Option UInt64 := do
  let p ← position d heap i skip l
  return (ByteIO.layout l).read profile (fun lane => heap[p.region]![p.offset + lane]!)

def store (profile : ByteIO.Host) (d : Descriptor) (heap : Heap) (i : UInt64) (skip : Nat) (l : ByteLayout)
    (v : UInt64) : Option Heap := do
  let p ← position d heap i skip l
  let writes := (ByteIO.layout l).write profile v
  let data := writes.foldl (fun (data : ByteArray) part => data.set! (p.offset + part.1) part.2) heap[p.region]!
  return heap.set! p.region data

end Vive.C.Views.Packed
