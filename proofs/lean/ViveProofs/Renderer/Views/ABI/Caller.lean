-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Public.Parser
import Vive.C.Views.Worker.Variables
import ViveProofs.Renderer.ByteIO.Order

/-! A host supplies the logical scalar and descriptor operands. The
    input byte allocations and output word objects inhabit one heap.
    Object pointers have the integer addresses given by the host
    allocation bases. Their byte order is a target parameter. -/
namespace ViveProofs.Renderer.Views.ABI
open Vive.C.Views

structure Caller where
  bases : Bases
  inputs : List Value
  results : Nat → Option Location
  bigEndian : Bool

def Caller.view (h : Caller) (i : Nat) : Descriptor :=
  match h.inputs[i]? with
  | some (.view d) => d
  | _ => ⟨none,0⟩

def Caller.addresses (h : Caller) : Addresses where
  base i := (h.view i).address h.bases
  size i := (h.view i).len
  result i := ((h.results i).map (Location.address h.bases)).getD 0

def Caller.actuals (h : Caller) (n : Nat) : Slots :=
  ((h.inputs.map some) ++ List.replicate n none).toArray

def Caller.loc (h : Caller) (k : Nat × Nat) := (h.results k.1).map (·.plus k.2)

def atByte (big : Bool) (x : UInt64) (lane : Nat) := (ByteIO.encode big 8 x.toNat)[lane]!

def positions (n : Nat) := (List.range n).flatMap fun j => (List.range 8).map (j,·)

def Objects (h : Caller) (n : Nat) (m : Heap) :=
  ∀ k ∈ positions n, ∃ p, h.loc k = some p ∧ p.live m

/-- Publish the word results in declaration order. A host supplies
    live, aligned, writable uint64_t objects. The heap describes
    their byte representations. -/
def putResults (h : Caller) (values : List UInt64) (m : Heap) : List (Nat × Nat) → Option Heap
  | [] => some m
  | k::rest => do
    let p ← h.loc k
    let m ← p.store? m (atByte h.bigEndian values[k.1]! k.2)
    putResults h values m rest

def publish (h : Caller) (values : List UInt64) (m : Heap) :=
  putResults h values m (positions values.length)

def Caller.read (h : Caller) (i : Nat) (m : Heap) : Option UInt64 := do
  let bytes ← (List.range 8).mapM fun j => (h.loc (i,j)).bind (·.load? m)
  return (ByteIO.decode h.bigEndian bytes).toUInt64

end ViveProofs.Renderer.Views.ABI
