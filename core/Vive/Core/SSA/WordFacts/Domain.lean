-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitCount
import Vive.Core.IR.Comparison

/-! Inclusive bounds and known zero and one bits for a word. These
    transfers apply to operands from any representation. -/
namespace Vive.Core.SSA.WordFacts
open IR (Bin Cmp)

abbrev Mask := UInt64
def all : Mask := 0xffffffffffffffff

/-- Every lower bit can carry into the highest observed output bit. -/
def through (mask : Mask) : Mask :=
  let a := mask ||| (mask >>> 1)
  let b := a ||| (a >>> 2)
  let c := b ||| (b >>> 4)
  let d := c ||| (c >>> 8)
  let e := d ||| (d >>> 16)
  e ||| (e >>> 32)

structure Known where
  low : UInt64 := 0
  high : UInt64 := 0xffffffffffffffff
  zeros : Mask := 0
  ones : Mask := 0
  deriving Inhabited, DecidableEq

def literal (n : UInt64) : Known := ⟨n,n,~~~n,n⟩
def interval (low high : UInt64) : Known := ⟨low,high,~~~(through high),0⟩
def bitwise (zeros ones : Mask) : Known := ⟨ones,~~~zeros,zeros,ones⟩

def Known.join (a b : Known) : Known :=
  ⟨min a.low b.low,max a.high b.high,a.zeros &&& b.zeros,a.ones &&& b.ones⟩

/-- Can the shifted, masked window be zero only when its input is zero? -/
def Known.preservesZero (a : Known) (count mask : UInt64) : Bool :=
  let shift := count % 64
  let needed := through (a.high >>> shift)
  (shift == 0 || a.low >>> shift != 0) && needed &&& mask == needed

def binKnown (op : Bin) (a b : Known) : Known :=
  if a.low == a.high && b.low == b.high then literal (op.eval a.low b.low) else match op with
  | .band => bitwise (a.zeros ||| b.zeros) (a.ones &&& b.ones)
  | .bor => bitwise (a.zeros &&& b.zeros) (a.ones ||| b.ones)
  | .xor => bitwise ((a.zeros &&& b.zeros) ||| (a.ones &&& b.ones))
                    ((a.zeros &&& b.ones) ||| (a.ones &&& b.zeros))
  | .add => if a.high ≤ all - b.high then interval (a.low+b.low) (a.high+b.high) else {}
  | .sub => if b.high ≤ a.low then interval (a.low-b.high) (a.high-b.low) else {}
  | .mul => if a.high.toNat*b.high.toNat < UInt64.size then interval (a.low*b.low) (a.high*b.high) else {}
  | .mulHi => interval (IR.Bin.eval .mulHi a.low b.low) (IR.Bin.eval .mulHi a.high b.high)
  | .shl => if b.high < 64 && a.high ≤ all >>> b.high then interval (a.low <<< b.low) (a.high <<< b.high) else {}
  | .shr => if b.high < 64 then interval (a.low >>> b.high) (a.high >>> b.low) else {}
  | _ => {}

def divKnown (quot : Bool) (a b : Known) : Known :=
  if b.high == 0 then {} else
  if quot then interval (a.low / b.high) (a.high / max b.low 1)
  else interval 0 (min a.high (b.high - 1))

def countKnown (side : BitEnd) (a : Known) : Known :=
  if a.low == a.high then literal (side.count a.low) else interval 0 64

def Known.refine (base : Known) (relation : IR.WordRelation) (n : UInt64) : Known := Id.run do
  let low := max base.low.toNat (relation.lowerBound n.toNat)
  let high := min base.high.toNat (relation.upperBound n.toNat)
  if high < low then return base
  if low == high then return literal low.toUInt64
  return {base with
    low := low.toUInt64, high := high.toUInt64
    zeros := base.zeros ||| ~~~(through high.toUInt64)}

/-- Propagate a comparison edge using the opposite operand's relevant bound. -/
def narrow (base other : Known) : IR.WordRelation → Known
  | .equal => (base.refine .atLeast other.low).refine .atMost other.high
  | .different => if other.low == other.high then base.refine .different other.low else base
  | .less => base.refine .less other.high
  | .atMost => base.refine .atMost other.high
  | .greater => base.refine .greater other.low
  | .atLeast => base.refine .atLeast other.low

/-- In a conditional value, a picked comparand carries the bounds
    learned from its own branch. Other values keep their prior facts. -/
@[inline] def onArm [DecidableEq α] (rel : IR.WordRelation) (a b arm : α) (left right value : Known) :=
  if arm = a then narrow left right rel
  else if arm = b then narrow right left rel.flip
  else value

@[inline] def selectArms [DecidableEq α] (cmp : Cmp) (a b x y : α) (left right yes no : Known) :=
  (onArm (cmp.edge true) a b x left right yes).join (onArm (cmp.edge false) a b y left right no)

def compare? (c : Cmp) (a b : Known) : Option Bool :=
  c.onIntervals a.low a.high b.low b.high

end Vive.Core.SSA.WordFacts
