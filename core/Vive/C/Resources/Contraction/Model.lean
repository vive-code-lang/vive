-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Growth.Model

/-! Model the native contraction target, before the no-op, release
and realloc branches. The realloc hook receives the previous
allocation pointer and the entire requested prefix in bytes. -/
namespace Vive.C.Resources.Contraction

inductive Field where
  | floor | capacity | length | target | stride
  deriving DecidableEq, Repr

def Field.value (s : Storage) (floor target width : UInt64) : Field → UInt64
  | .floor => floor
  | .capacity => s.capacity.toUInt64
  | .length => s.len.toUInt64
  | .target => target
  | .stride => width

structure Bound where
  ceiling : Field
  kept : Field
  live : Field
  high : Field
  low : Field
  deriving DecidableEq, Repr

def Bound.eval (b : Bound) (s : Storage) (floor : UInt64) :=
  let read := Field.value s floor 0 0
  if floor ≥ read b.ceiling then read b.kept else if floor > read b.live then read b.high else read b.low

structure Library where
  bound : Bound
  unchanged : Field
  discard : Field
  count : Field
  width : Field
  published : Field
  deriving DecidableEq, Repr

def expected : Library :=
  ⟨⟨.capacity,.capacity,.length,.floor,.length⟩,.capacity,.target,.target,.stride,.target⟩

inductive Change where
  | retained
  | cleared (out : Storage) (allocation : Allocation)
  | relocated (answer : Growth.Answer)
  deriving DecidableEq, Repr

def Library.execute (body : Library) (free : Retire) (alloc : Growth.Reallocator)
    (s : Storage) (floor width : UInt64) : Option Change :=
  let size := body.bound.eval s floor
  let read := Field.value s floor size width
  if size = read body.unchanged then some .retained
  else if read body.discard = 0 then (free s).map fun (c,a) => .cleared c a
  else some (.relocated (Growth.call alloc s (read body.count * read body.width) (read body.published)))

def target (s : Storage) (floor : UInt64) := max s.len floor.toNat

def plan (alloc : Growth.Reallocator) (s : Storage) (floor width : UInt64) :=
  let n := target s floor
  if s.capacity ≤ n then Change.retained
  else if n = 0 then .cleared s.cleared s.allocation
  else .relocated (Growth.call alloc s (n.toUInt64*width) n.toUInt64)

end Vive.C.Resources.Contraction
