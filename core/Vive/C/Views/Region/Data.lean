-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Shape
import Vive.C.Views.Packed.Memory
import Vive.IEEE.Ambient.Reduction

/-!
# Read-only data loop in a guarded native arithmetic region

An element access uses a GNU-compatible aligned(1), may_alias type.
Pointer indexing scales its element index by the size of this type.
The active VV_BIG_WORD or VV_LITTLE_WORD conversion orders the bytes
before the bitcast. Loads require an address within the actual heap.
The loop body evaluates one parsed formula under driver policy and
publishes the accumulator after the final test.
-/

namespace Vive.C.Views.Region

open IEEE
open IEEE.Ambient.Formula (Run Host)

def bytes : Precision → Nat
  | .binary32 => 4
  | .binary64 => 8

def layout : Precision → Bool → Core.ByteLayout
  | .binary32,false => .u32le
  | .binary32,true => .u32be
  | .binary64,false => .u64le
  | .binary64,true => .u64be

def width : Precision → ByteIO.Width
  | .binary32 => .w32
  | .binary64 => .w64

structure Load where
  stream : Nat
  big : Bool
  offset : Nat
  raw : Nat
  deriving Repr, DecidableEq

structure Sample extends Load where
  value : Nat
  shift : Option IEEE.Ambient.Reduction.Translation
  deriving Repr, DecidableEq

structure Data where
  name : String
  params : Params
  p : Precision
  seed : Integer
  rank : Nat
  initial : Integer
  limit : Nat
  samples : List Sample
  captured : List Nat
  expr : Expression
  accumulator : Nat
  nextValue : Nat
  output : Nat
  typed : Bool

structure Kernel where
  shape : Shape
  data : Data

structure Args where
  values : Nat → UInt64
  views : Nat → Descriptor
  heap : Heap

def Shape.admits (s : Shape) (args : Args) := s.ready args.values (fun i => (args.views i).len)

def Load.read (x : Load) (p : Precision) (platform : ByteIO.Host) (args : Args) (i : UInt64) : Option UInt64 := do
  let copy ← platform.select (some ⟨width p,x.big⟩)
  let offset := i.toNat * bytes p
  guard (offset < 2^64)
  let pos ← Packed.position (args.views x.stream) args.heap offset.toUInt64 0 (layout p x.big)
  return copy.load (ByteIO.sample (bytes p) (fun k => args.heap[pos.region]![pos.offset+k]!))

def Data.loaded (d : Data) (platform : ByteIO.Host) (args : Args) (i : UInt64) :=
  d.samples.mapM (fun s => s.toLoad.read d.p platform args (IEEE.Ambient.Reduction.track s.shift args.values i))

def Data.constants (d : Data) (values : Nat → UInt64) :=
  d.captured.map fun i => Ambient.wordBits (Ambient.bits d.p (values i))

def Data.elements (d : Data) (platform : ByteIO.Host) (args : Args) (i : UInt64) :=
  (d.loaded platform args i).map (· ++ d.constants args.values)

/-- Each step loads its words, then threads the host state through one arithmetic operation. -/
inductive Loop (host : Host σ) (p : Precision) (expr : Expression) (limit : UInt64)
    (load : UInt64 → Option (List UInt64)) : UInt64 → Raw p → σ → Raw p → σ → Prop where
  | finish {sum : Raw p} (exit_ : ¬ i < limit) : Loop host p expr limit load i sum st sum st
  | advance {sum value result : Raw p} (enter : i < limit) (loaded : load i = some xs)
      (compute : Ambient.Reduction.operation host p expr sum xs st value mid)
      (rest : Loop host p expr limit load (i+1) value mid result after) :
      Loop host p expr limit load i sum st result after

def Data.Runs (d : Data) (platform : ByteIO.Host) (args : Args) (host : Host σ) :=
  Loop host d.p d.expr (args.values d.limit) (d.elements platform args)
    (d.initial.eval args.values) (Ambient.bits d.p (d.seed.eval args.values))

def Data.publishes (d : Data) (platform : ByteIO.Host) (args : Args) (host : Host σ) (st : σ) (result : UInt64) (last : σ) :=
  ∃ v, d.Runs platform args host st v last ∧ result = Ambient.wordBits v

def Sample.guardFor (r : Sample) (p : Precision) : Stream := ⟨r.offset,r.stream,Window.linear (bytes p).toUInt64,r.shift⟩

def Kernel.Agrees (k : Kernel) :=
  k.shape.start = k.data.initial ∧ k.shape.stop = k.data.limit ∧ k.shape.streams = k.data.samples.map (·.guardFor k.data.p)

instance : Decidable (Kernel.Agrees k) := by unfold Kernel.Agrees; infer_instance

end Vive.C.Views.Region
