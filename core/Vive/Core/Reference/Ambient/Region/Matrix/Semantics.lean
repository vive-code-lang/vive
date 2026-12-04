-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Region.Matrix.Plan

/-!
A row-major reduction over natural-number coordinates. The host may choose any result that its arithmetic contract permits. Reading a row uses the memory after every preceding row has been written.
-/

namespace Vive.Core.Reference.Ambient.Region.Matrix

open IEEE
open IEEE.Ambient (wordBits)
open IEEE.Ambient.Formula (Host Run)
open IEEE.Ambient.Reduction (fold)

structure Problem where
  p : Precision
  expr : Expression
  initial : Raw p
  source : ByteView
  load : ByteLayout
  dest : ByteView
  store : ByteLayout
  cols : Nat

def Problem.fits (a : Problem) (rows : Nat) :=
  rows*a.cols*a.load.bytes ≤ a.source.length ∧ rows*a.store.bytes ≤ a.dest.length

def Problem.read (a : Problem) (m : Memory) (i j : Nat) :=
  [a.source.wordAt m ((i*a.cols + j)*a.load.bytes) a.load]

def Problem.row (a : Problem) (h : Host σ) (m : Memory) (i : Nat) :=
  fold h a.p a.expr (a.read m i) 0 a.initial a.cols

def Problem.save (a : Problem) (m : Memory) (i : Nat) (v : Raw a.p) :=
  RepeatedStores.writeField a.dest m (i*a.store.bytes) (wordBits v) a.store

def Problem.run (a : Problem) (h : Host σ) (m : Memory) (i : Nat) : Nat → Run σ Memory
  | 0 => pure m
  | n+1 => do
    let v ← a.row h m i
    a.run h (a.save m i v) (i+1) n

end Vive.Core.Reference.Ambient.Region.Matrix
