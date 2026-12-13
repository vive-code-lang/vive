-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Region.Reader
import Vive.Core.CopyBytes.Writes

/-!
# A rowwise reduction in Core

The first two arguments are the read and write byte views;
arguments two and three are the row and column counts. The
inner plan evaluates the provider reduction for one row in
the current memory. Each complete row commits its accumulator
before the next row is evaluated, including when the views alias.
The caller's result is the number of completed rows.
-/

namespace Vive.Core.Reference.Ambient.Region.Matrix

open IEEE.Ambient (wordBits)
open IEEE.Ambient.Formula (Host Run)

structure Map where
  inner : Region.Plan
  row : Nat
  dest : Nat
  bits : Nat
  layout : ByteLayout

def Map.offset (d : Map) (x : Region.Input) := x.row*d.layout.bytes.toUInt64

def Map.write (d : Map) (x : Region.Input) (v : IEEE.Raw d.inner.p) :=
  RepeatedStores.writeField (x.views 1) x.mem (d.offset x).toNat (wordBits v) d.layout

def Map.next (d : Map) (x : Region.Input) (v : IEEE.Raw d.inner.p) : Region.Input :=
  {x with mem := d.write x v, row := x.row+1}

def Map.fold (d : Map) (host : Host σ) (x : Region.Input) : Nat → Run σ Memory
  | 0 => pure x.mem
  | n+1 => do
    let v ← d.inner.sum x host
    d.fold host (d.next x v) n

structure Ready (d : Map) (x : Region.Input) : Prop where
  read : ∀ mem row, row < x.words 2 → Region.Ready d.inner {x with mem,row}
  store : ∀ row, row < x.words 2 →
    (row*d.layout.bytes.toUInt64).toNat + d.layout.bytes ≤ (x.views 1).length ∧
    (x.views 1).external ∧ row.toNat * d.layout.bytes.toUInt64.toNat < 2^64
  width : ∀ v : IEEE.Raw d.inner.p, wordBits v ≤ d.layout.maxValue

def Map.inputs := [PortKind.view,.edit,.word,.word,.empty]

def Map.test (d : Map) : Op := .cmp .lt (.reg d.row) (.reg 2)
def Map.locate (d : Map) : List Rule := [.rowOffset d.row d.dest d.layout.bytes.toUInt64,.takeBits d.bits]
def Map.store (d : Map) : Op := .byteStore 1 (.reg d.dest) (.reg d.bits) d.layout
def Map.record (d : Map) := (d.inner.accumulator,Atom.sum) :: d.inner.bound
def Map.values (d : Map) := (d.dest,Atom.resultOffset d.layout.bytes.toUInt64) :: (d.bits,.carrier) :: d.record
def Map.advanced (d : Map) := (d.row,Atom.rowNext) :: d.inner.intro
def Map.done (d : Map) := d.inner.ports.put (4,.word 2)

structure Prefix (d : Map) (p : Checked) (q : CheckedProc) where
  cycle : Cycle d.inner p q
  aligned : d.inner.aligned q
  args : d.inner.args = Map.inputs
  captured : d.inner.row = some d.row
  head : Nat
  yes : Nat
  no : Nat
  write : Nat
  resume : Nat
  refused : Nat
  begin_ : Walk d.inner q 0 d.inner.intro [.beginRow d.row] head d.inner.bound
  decision : q.code[head]? = some (.step d.test yes no)
  setup : Walk d.inner q yes d.inner.bound [.seed,.init] cycle.head d.inner.invariant
  address : Walk d.inner q cycle.done d.inner.invariant d.locate write d.values
  store : q.code[write]? = some (.step d.store resume refused)
  advance : Walk d.inner q resume d.record [.clearSum,.advanceRow d.row] head d.advanced

structure Code (d : Map) (p : Checked) (q : CheckedProc) extends Prefix d p q where
  ret : Nat
  result : Walk d.inner q no d.inner.bound [.alias 4 2 false] ret d.done
  finish : q.code[ret]? = some (.ret true)

instance : CoeHead (Code d p q) (Prefix d p q) := ⟨Code.toPrefix⟩

end Vive.Core.Reference.Ambient.Region.Matrix
