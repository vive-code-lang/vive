-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Expression
import Vive.Core.LowWordPlan

namespace Vive.Core.Loops.Lanes

/-- The unsigned upper bound and the diameter of a signed interval around zero.
    Diameter 2r represents [-r,r]. Diameter 2r-1 represents [-r,r-1], including
    the entire signed range of a two's-complement lane when 2r is its modulus. -/
structure WordRange where
  upper : Nat
  diameter : Nat
  deriving Inhabited

def WordRange.zigzag : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

def WordRange.radius (r : WordRange) := (r.diameter + 1) / 2
def WordRange.signed32 (r : WordRange) : Bool := r.diameter < UInt32.size
def WordRange.unsigned (n : Nat) : WordRange := ⟨n,2*n⟩

def Value.range (facts : Array WordRange) : Value → WordRange
  | .literal w => ⟨w.toNat,WordRange.zigzag w.toBitVec.toInt⟩
  | .input _ => .unsigned StoredWord.wordMax
  | .term k => facts[k]?.getD (.unsigned StoredWord.wordMax)

def WordRange.capped (upper diameter : Nat) : WordRange := ⟨upper,min (2*upper) diameter⟩

def WordRange.symmetric (upper radius : Nat) : WordRange := .capped upper (2*radius)

/-- Each block of 2^(shift+1) zigzag codes maps to the pair q and -q-1.
    At a block boundary only q is included. One more code includes -q-1. -/
def WordRange.shiftDiameter (diameter shift : Nat) : Nat :=
  let block := 2 * 2^shift
  let q := diameter / block
  2*q + if diameter % block == 0 then 0 else 1

def Value.minShift (width : IR.WordWidth) : Value → Nat
  | .literal k => k.toNat % width.bits
  | _ => 0

def Term.range (facts : Array WordRange) (upper : Nat) : Term → WordRange
  | .trunc _ .i32 _ => .capped upper 0xffffffff
  | .magnitude x => .unsigned (min upper (x.range facts).radius)
  | .select _ a b => .capped upper (max (a.range facts).diameter (b.range facts).diameter)
  | .binary .add a b => .symmetric upper ((a.range facts).radius + (b.range facts).radius)
  | .binary .sub a b =>
    let x := a.range facts
    let y := b.range facts
    .symmetric upper (min (x.radius + y.radius) (max x.upper y.upper))
  | .binary .mul a b => .symmetric upper ((a.range facts).radius * (b.range facts).radius)
  | .binary .shl a (.literal k) => .symmetric upper ((a.range facts).radius * 2^(k.toNat%64))
  | .binary (.ashr width) a count =>
    let diameter := min (a.range facts).diameter (2^width.bits-1)
    .capped upper (WordRange.shiftDiameter diameter (count.minShift width))
  | _ => .unsigned upper

structure WordRanges where
  bounds : StoredWord.Bounds := #[]
  facts : Array WordRange := #[]
  deriving Inhabited

/-- How to recover the full Core word from a native lane. An unsigned upper
    bound wins when either extension would give the same value. -/
inductive WordRep where
  | unsigned32 | signed32 | word
  deriving BEq, Inhabited

/-- All unsigned integers through twice the implicit leading bit are exact. -/
def binary64WordLimit : Nat := 2 * IEEE.Precision.binary64.unit

def Value.wordRep (v : Value) (ranges : WordRanges) : WordRep :=
  let range := v.range ranges.facts
  if range.upper < UInt32.size then .unsigned32 else if range.signed32 then .signed32 else .word

/-- Signedness of a 32-bit operand that denotes the same integer as the
    wide input. Every unsigned low word is nonnegative in a signed 64-bit
    carrier. A negative 32-bit value requires a signed source. -/
def Value.integer32? (x : Value) (ranges : WordRanges) (signed : Bool) : Option Bool :=
  match x.wordRep ranges with
  | .unsigned32 => some false
  | .signed32 => if signed then some true else none
  | .word => none

def WordRanges.push (s : WordRanges) (term : Term) : WordRanges :=
  let upper := term.upperBound s.bounds
  ⟨s.bounds.push (StoredWord.encode upper), s.facts.push (term.range s.facts upper)⟩

def Body.wordRanges (body : Body) : WordRanges :=
  body.terms.foldl WordRanges.push {}

/-- The unsigned bound can exclude every negative representative. -/
def WordRange.negativeRadius (r : WordRange) := if r.upper < 2^63 then 0 else r.radius

/-- Nonnegative values are at most diameter/2. After projection, the first
    possible negative value is 2^32 minus its maximum magnitude. Each
    nonnegative interval must stay below the other projected negatives. -/
def WordRanges.compare32 (ranges : WordRanges) (test : Test) : Bool :=
  let x := test.left.range ranges.facts
  let y := test.right.range ranges.facts
  x.diameter / 2 + y.negativeRadius < UInt32.size && y.diameter / 2 + x.negativeRadius < UInt32.size

private def demand (full : Array Bool) : Value → Array Bool
  | .term i => full.set! i true
  | _ => full

/-- An observation of a low word can pass through modular operations
    (LowWord.modular_congr) and either arm of a selection. A comparison can use
    low words when they preserve its order (Plan.compare32_sound).
    Checked exits and addresses use the original words.
    A narrow arithmetic shift needs only the low word of each operand
    even for its full result (LowWord.shift_congr). A result known to fit
    in UInt32 is already exact. -/
def Body.fullWords (body : Body) (ranges : WordRanges) (reductions : Array Reduction)
    (writes : Array (Nat × Value)) : Array Bool := Id.run do
  let mut full := Array.replicate body.terms.size false
  for (dst,v) in body.fields do
    if dst.layout.bytes > 4 then full := demand full v
  for t in body.tests do full := demand (demand full t.left) t.right
  for r in reductions do full := demand full r.value
  for (_,v) in writes do full := demand full v
  for k in [:body.terms.size] do
    let i := body.terms.size - k - 1
    let node := body.terms[i]!
    if let .binary op .. := node then
      if LowWord.signedLow op then continue
    if !full[i]! || (Value.term i).wordRep ranges == .unsigned32 then
      if let .binary op .. := node then
        if LowWord.modular op then continue
      if let .select t .. := node then
        unless ranges.compare32 t do full := demand (demand full t.left) t.right
        continue
    full := node.operands.foldl demand (full.set! i true)
  return full

end Vive.Core.Loops.Lanes
