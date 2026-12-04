-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Storage

namespace Vive.C.Resources.Growth
/-- The combined payload allocator and observation hook returns
    an allocation identity or a null pointer. -/
abbrev Reallocator := Option Nat → UInt64 → Option Nat

structure Request where
  before : Option Nat
  bytes : UInt64
  result : Option Nat
  deriving DecidableEq, Repr

structure Answer where
  published : Option Storage
  request : Option Request
  deriving DecidableEq, Repr

inductive Variable where
  | count | capacity | stride | limit
  deriving DecidableEq, Repr

def Variable.read (s : Storage) (n w : UInt64) : Variable → UInt64
  | .count => n
  | .capacity => s.capacity.toUInt64
  | .stride => w
  | .limit => 18446744073709551615

/-- Operands of the two comparisons, allocation size and final
    capacity assignment, in the order read from the helper. -/
structure Reserve where
  lhs : Variable
  rhs : Variable
  tested : Variable
  max : Variable
  divisor : Variable
  cells : Variable
  width : Variable
  publish : Variable
  deriving DecidableEq, Repr

def call (alloc : Reallocator) (s : Storage) (bytes n : UInt64) : Answer :=
  let result := alloc s.pointer bytes
  let updated := result.map (fun id => {s with pointer := some id, capacity := n.toNat})
  ⟨updated,some ⟨s.pointer,bytes,result⟩⟩

def Reserve.eval (r : Reserve) (alloc : Reallocator) (s : Storage) (n width : UInt64) : Option Answer :=
  let read := Variable.read s n width
  if read r.lhs ≤ read r.rhs then some ⟨some s,none⟩
  else if read r.divisor = 0 then none
  else if read r.tested > read r.max / read r.divisor then some ⟨none,none⟩
  else some (call alloc s (read r.cells * read r.width) (read r.publish))

structure Init where
  count : Variable
  width : Variable
  deriving DecidableEq, Repr

def vacant : Storage := ⟨none,0,0,.buffer⟩

structure Library where
  reserve : Reserve
  init : Init
  deriving DecidableEq, Repr

def Library.start (f : Library) (alloc : Reallocator) (n width : UInt64) : Option Answer :=
  f.reserve.eval alloc vacant (f.init.count.read vacant n width) (f.init.width.read vacant n width)

def expected : Library := ⟨⟨.count,.capacity,.count,.limit,.stride,.count,.stride,.count⟩,⟨.count,.stride⟩⟩

end Vive.C.Resources.Growth
