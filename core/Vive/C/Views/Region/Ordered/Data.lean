-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Matrix.Data

/-!
The ordered helper first runs the matrix data loop. Its final loop reads the first stored row and the current row, then updates the first row in place. The outer preflight covers the additional reads and writes.
-/

namespace Vive.C.Views.Region.Ordered

open IEEE
open IEEE.Ambient (bits)
open IEEE.Ambient.Formula (Host)


structure Final where
  cursor : Nat
  offset : Nat
  first : Nat
  raw : Nat
  output : Nat

def finalGuard (k : Matrix.Kernel) (args : Args) :=
  let w := (bytes k.p).toUInt64
  let n := (args.views 1).len
  if 1 < args.values 2 then
    !(0 > n || n - 0 < w) && (Window.linear w).check 1 (args.values 2) n && !(0 > n || n - 0 < w)
  else true

def admits (k : Matrix.Kernel) (args : Args) := k.admits args && finalGuard k args

def element (k : Matrix.Kernel) (h : ByteIO.Host) (args : Args) (i : UInt64) :=
  (Load.mk 1 k.outputBig k.geometry.dest k.word).read k.p h args i

inductive Finish (k : Matrix.Kernel) (p : ByteIO.Host) (host : Host σ) : Args → UInt64 → σ → Heap → σ → Prop where
  | done (stop : ¬ i < args.values 2) : Finish k p host args i st args.heap st
  | step (enter : i < args.values 2) (first : element k p args 0 = some a) (second : element k p args i = some b)
      (call : Ambient.Reduction.operation host k.p k.expr (bits k.p a) [b] st v mid)
      (wrote : k.store p args 0 v = some heap)
      (tail : Finish k p host {args with heap} (i+1) mid out last) : Finish k p host args i st out last

def Runs (k : Matrix.Kernel) (p : ByteIO.Host) (host : Host σ) (args : Args) (st : σ) (out : Heap) (last : σ) :=
  ∃ heap mid, Matrix.Rows k p host args 0 st heap mid ∧ Finish k p host {args with heap} 1 mid out last

def accepts (k : Matrix.Kernel) (f : Option Final) (args : Args) := if f.isSome then admits k args else k.admits args

def perform (k : Matrix.Kernel) (f : Option Final) (p : ByteIO.Host) (host : Host σ) (args : Args) (st : σ) (out : Heap) (last : σ) :=
  match f with
  | none => Matrix.Rows k p host args 0 st out last
  | some _ => Runs k p host args st out last

end Vive.C.Views.Region.Ordered
