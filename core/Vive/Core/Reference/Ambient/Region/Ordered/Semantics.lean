-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Region.Matrix.Semantics

/-!
An ordered reduction writes the row results, then accumulates each stored result after the first into the first cell. Both phases use natural-number indices and the same host arithmetic.
-/

namespace Vive.Core.Reference.Ambient.Region.Ordered

open Matrix (Problem)
open IEEE.Ambient (bits)
open IEEE.Ambient.Formula (Run Host)

def value (p : Problem) (m : Memory) (i : Nat) := p.dest.wordAt m (i*p.store.bytes) p.store
def step (p : Problem) (h : Host σ) (m : Memory) (i : Nat) :=
  IEEE.Ambient.Reduction.operation h p.p p.expr (bits p.p (value p m 0)) [value p m i]

def accumulate (p : Problem) (h : Host σ) (m : Memory) (i : Nat) : Nat → Run σ Memory
  | 0 => pure m
  | n+1 => do
    let v ← step p h m i
    accumulate p h (p.save m 0 v) (i+1) n

def solve (p : Problem) (h : Host σ) (m : Memory) (rows : Nat) : Run σ Memory := do
  let written ← p.run h m 0 rows
  accumulate p h written 1 (rows-1)

end Vive.Core.Reference.Ambient.Region.Ordered
