-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Body

namespace Vive.Core.Loops.Lanes

/-- Only target spelling varies. Both backends consume the same operands,
original-width arithmetic, acceptance tests, and lane numbering. -/
structure Syntax where
  word : Arg → String
  binary : Bin → String → String → String
  compare : Cmp → String → String → String
  choose : String → String → String → String
  narrow : Nat → String → String
  read : Nat → String → String
  extent : Nat → String

def storageBits (cap : Nat) :=
  if cap < 2^8 then 8 else if cap < 2^16 then 16 else if cap < 2^32 then 32 else 64

def Syntax.index (s : Syntax) (span : Span) (lane : Option String) : String :=
  let base := s.word (.reg span.cursor)
  let start := if span.offset == 0 then base else
    "(" ++ s.binary .add base (s.word (.lit span.offset.toUInt64)) ++ ")"
  lane.elim start fun i => "(" ++ s.binary .add start i ++ ")"

def Syntax.value (s : Syntax) (plan : Plan p) : Value → String
  | .literal n => s.word (.lit n)
  | .input i =>
    let word := s.word (.reg i)
    if plan.cursors.contains i then "(" ++ s.binary .add word "lane" ++ ")" else word
  | .term k => s!"lv{k}"

private def uniform (cursors : Array Nat) : Value → Bool
  | .input i => !cursors.contains i
  | .literal _ => true
  | .term _ => false

private def ordered : Cmp → Bool
  | .eq => false
  | .lt | .le => true

def Syntax.test (s : Syntax) (plan : Plan p) (bounds : StoredWord.Bounds) (t : Test) : String :=
  let bits := fun v => storageBits (StoredWord.argBound bounds (Value.boundArg bounds v))
  let x := s.value plan t.left
  let y := s.value plan t.right
  let leftBits := bits t.left
  let rightBits := bits t.right
  -- A uniform, full-width capture can be compared against narrow lanes in
  -- their native width. Its out-of-range case has one result for every lane.
  let pred := if (leftBits < rightBits && uniform plan.cursors t.right) ||
      (rightBits < leftBits && uniform plan.cursors t.left) then
    let width := min leftBits rightBits
    let cap := s.word (.lit (UInt64.ofNat (2^width - 1)))
    let wide := if leftBits < rightBits then y else x
    let cmpLane := "(" ++ s.compare t.cmp (s.narrow width x) (s.narrow width y) ++ ")"
    if leftBits < rightBits && ordered t.cmp then s!"({wide} > {cap} || {cmpLane})"
      else s!"({wide} <= {cap} && {cmpLane})"
  else if max leftBits rightBits < 64 then
    s.compare t.cmp (s.narrow (max leftBits rightBits) x) (s.narrow (max leftBits rightBits) y)
  else s.compare t.cmp x y
  (if t.takeTrue then "(" else "!(") ++ pred ++ ")"

def Syntax.expression (s : Syntax) (plan : Plan p) (bounds : StoredWord.Bounds) : Term → String
  | .readByte span => s.read span.view (s.index span (some "lane"))
  | .extent v => s.extent v
  | .binary op x y => s.binary op (s.value plan x) (s.value plan y)
  | .select t a b => s.choose (s.test plan bounds t) (s.value plan a) (s.value plan b)

end Vive.Core.Loops.Lanes
