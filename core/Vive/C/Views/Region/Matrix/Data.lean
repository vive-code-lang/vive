-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Matrix.Shape

/-!
# Nested row-oriented arithmetic over byte views

The shape pass takes lengths, row and column counts. The data
pass reads a complete input row using its packed alias, evaluates
the expression in column order and writes the row accumulator
to the addressed output element. Each subsequent row starts in
the heap and numerical state left by that store.
-/

namespace Vive.C.Views.Region.Matrix

open IEEE
open IEEE.Ambient (bits wordBits)
open IEEE.Ambient.Formula (Host)

structure Geometry where
  row : Nat
  column : Nat
  base : Nat
  position : Nat
  offset : Nat
  dest : Nat
  deriving Repr, DecidableEq

def Geometry.positions (g : Geometry) := [g.row,g.column,g.base,g.position,g.offset,g.dest]

structure Kernel where
  shape : Shape
  geometry : Geometry
  guardFn : String
  dataFn : String
  p : Precision
  inputBig : Bool
  outputBig : Bool
  raw : Nat
  sample : Nat
  sum : Nat
  tmp : Nat
  word : Nat
  seed : UInt64
  expr : Expression

def sizes (args : Args) : Size := ⟨args.values 2,args.values 3,(args.views 0).len,(args.views 1).len⟩
def Kernel.admits (k : Kernel) (args : Args) := k.shape.ready (sizes args)
def Kernel.load (k : Kernel) : Load := ⟨0,k.inputBig,k.geometry.offset,k.raw⟩

def Kernel.store (k : Kernel) (platform : ByteIO.Host) (args : Args) (i : UInt64) (v : Raw k.p) : Option Heap := do
  let offset := i.toNat * bytes k.p
  guard (offset < 2^64)
  guard ((platform.select (some ⟨width k.p,k.outputBig⟩)).isSome)
  Packed.store platform (args.views 1) args.heap offset.toUInt64 0 (layout k.p k.outputBig) (wordBits v)

def Column (k : Kernel) (platform : ByteIO.Host) (env : Host σ) (args : Args) (i : UInt64) :=
  Loop env k.p k.expr (args.values 3) fun j =>
    (k.load.read k.p platform args (i * args.values 3 + j)).map (fun x => [x])

inductive Rows (k : Kernel) (platform : ByteIO.Host) (env : Host σ) : Args → UInt64 → σ → Heap → σ → Prop where
  | done (stop : ¬ i < args.values 2) : Rows k platform env args i st args.heap st
  | step (enter : i < args.values 2)
      (read : Column k platform env args i 0 (bits k.p k.seed) st v mid)
      (wrote : k.store platform args i v = some heap)
      (tail : Rows k platform env {args with heap} (i+1) mid out last) : Rows k platform env args i st out last

def valid (k : Kernel) : Prop := k.shape = Shape.linear (bytes k.p).toUInt64 ∧ k.seed.toNat < 2^k.p.width
instance : Decidable (valid k) := by unfold valid;infer_instance

end Vive.C.Views.Region.Matrix
