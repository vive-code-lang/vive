-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Model

/-! An ordered copy reads a complete element from the current heap before
    storing it. Traversal coordinates increase in execution order even
    for descending physical addresses. -/
namespace Vive.C.Copying.Ordered

structure Region where
  n : Nat
  src : Nat
  dst : Nat
  reverse : Bool
  deriving Repr, DecidableEq

def Region.point (r : Region) (base i : Nat) := base + if r.reverse then r.n - 1 - i else i

def Region.part (r : Region) (base start width : Nat) := base + if r.reverse then r.n - start - width else start

def Region.distance (r : Region) := if r.reverse then r.src - r.dst else r.dst - r.src

def Region.independent (r : Region) :=
  r.src + r.n ≤ r.dst ∨ r.dst + r.n ≤ r.src ∨ r.distance = 0

structure Transfer where
  n : Nat
  src : Nat
  dst : Nat
  deriving Repr, DecidableEq

def Transfer.snapshot (s : Transfer) (heap : Bytes α) (i : Nat) :=
  if s.dst ≤ i ∧ i < s.dst + s.n then heap (s.src + (i - s.dst)) else heap i

def Region.lane (r : Region) (start width : Nat) : Transfer :=
  ⟨width,r.part r.src start width,r.part r.dst start width⟩

def Region.repeatFrom (r : Region) (done width : Nat) : Transfer :=
  ⟨width,r.part r.dst 0 width,r.part r.dst done width⟩

def Region.whole (r : Region) : Transfer := ⟨r.n,r.src,r.dst⟩

def lanes (r : Region) (width : Nat) : Nat → Nat → Bytes α → Bytes α
  | 0,_,heap => heap
  | k+1,start,heap => lanes r width k (start+width) ((r.lane start width).snapshot heap)

def original (r : Region) (width count : Nat) (heap : Bytes α) := lanes r width count 0 heap

end Vive.C.Copying.Ordered
