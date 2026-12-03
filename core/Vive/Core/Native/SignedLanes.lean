-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Render
import Vive.C.Word
import Vive.IEEE
import Vive.Core.WordNarrow.Shift

namespace Vive.Core.Native.SignedLanes

open Loops.Lanes

def ranges? (plan : Plan p) : Option WordRanges := do
  guard (!plan.hasFloat && plan.fittedMap)
  let rs := plan.ranges.get
  guard (rs.facts.any fun r => UInt32.size ≤ r.upper && r.signed32)
  return rs

/-- Toggling the sign bit then subtracting its weight gives an integer in
    [INT32_MIN, INT32_MAX]. The exact signed cast exposes a sign extension
    to the C compiler at full-word observations, including comparisons. -/
def word (ranges : Option WordRanges) (i : Nat) : String :=
  let name := s!"lv{i}"
  if ranges.any (fun rs => (Value.term i).wordRep rs == .signed32) then
    s!"((uint64_t)(int32_t)((int64_t)({name} ^ UINT32_C(0x80000000)) - INT64_C(0x80000000)))"
  else name

private def low (s : Syntax) (plan : Plan p) : Value → String
  | .term k => s!"((uint32_t)lv{k})"
  | v => s!"((uint32_t)({s.value plan v}))"

private def shiftCap (cap : Value → Nat) : Value → Nat
  | .literal k => k.toNat % 64
  | v => cap v

private def fitsShift32 (cap : Value → Nat) (a b : Value) :=
  WordNarrow.fitsShift32 (cap a) (shiftCap cap b)

/-- Only the low 32 bits reach a narrow choice. Wrapping arithmetic and
    bitwise operations need only those bits of their inputs. A logical
    right shift can bring higher bits down, so require a bounded input.
    Leave shared nodes, reads and floating operations at their definitions. -/
private def lowExpr (s : Syntax) (plan : Plan p) (cap : Value → Nat) (uses : Array Nat)
    (depth : Nat) (v : Value) : StateM (Array Bool) (Option String) := do
  let depth + 1 := depth | return none
  let .term i := v | return none
  unless uses[i]! == 1 do return none
  let .binary op a b := plan.body.terms[i]! | return none
  let allowed : Bool := match op with
    | .add | .sub | .mul | .band | .bor | .xor => true
    | .shl => shiftCap cap b < 32
    | .shr => fitsShift32 cap a b
    | _ => false
  unless allowed do return none
  modify (·.set! i false)
  let x ← lowExpr s plan cap uses depth a
  let y ← lowExpr s plan cap uses depth b
  return some ("(" ++ C.binary op (x.getD (low s plan a)) (y.getD (low s plan b)) ++ ")")

/-- Compare at the compute width only when both full operands fit. -/
private def choice (s : Syntax) (plan : Plan p) (cap : Value → Nat) (uses : Array Nat)
    (t : Test) (a b : Value) : StateM (Array Bool) (Option String) := do
  let expr := lowExpr s plan cap uses 4
  let x ← expr a
  let y ← expr b
  if x.isNone && y.isNone then return none
  let bounds := plan.wordBounds.get
  let fits : Value → Bool := fun v => StoredWord.argBound bounds (v.boundArg bounds) < UInt32.size
  let mut pred := s.test plan bounds t
  if fits t.left && fits t.right then
    let l ← expr t.left
    let r ← expr t.right
    let cmp := s.compare t.cmp (l.getD (low s plan t.left)) (r.getD (low s plan t.right))
    pred := (if t.takeTrue then "(" else "!(") ++ cmp ++ ")"
  return some (s.choose pred (x.getD (low s plan a)) (y.getD (low s plan b)))

/-- Keep a short expression inside a narrow choice so C can predicate
    operations at their compute width before packing the result. -/
def choices (s : Syntax) (plan : Plan p) (cap : Value → Nat) (used : Array Bool) :
    Array Bool × Array (Option String) := Id.run do
  let bounds := plan.wordBounds.get
  let mut candidates := #[]
  for (node,i) in plan.body.terms.toList.zipIdx do
    if let .select t a b := node then
      if used[i]! then
        candidates := candidates.push (i,t,a,b)
  let mut choices := Array.replicate used.size none
  if candidates.isEmpty then return (used, choices)
  let mut uses := Array.replicate used.size 0
  let count := fun (ns : Array Nat) v => match v with
    | Value.term i => ns.set! i (ns[i]! + 1) | _ => ns
  let mut masked := Array.replicate used.size false
  for node in plan.body.terms do
    uses := node.operands.foldl count uses
    if let .binary .band x y := node then
      if let .term i := x then
        if cap y < UInt32.size then masked := masked.set! i true
      if let .term i := y then
        if cap x < UInt32.size then masked := masked.set! i true
  for t in plan.body.tests do uses := count (count uses t.left) t.right
  for (_,v) in plan.body.fields do uses := count uses v
  for (_,v) in plan.writebacks do uses := count uses v
  for r in plan.reductions do uses := count uses r.value
  let mut live := used
  for (i,t,a,b) in candidates do
    -- A sole narrow mask after the choice discards the high bits of either
    -- arm. Any other observer, including a live writeback, needs the word.
    let fits := decide (StoredWord.decode bounds[i]! < UInt32.size)
    unless fits || (uses[i]! == 1 && masked[i]!) do continue
    -- For a wide choice, keep evaluation of both truncated arms outside
    -- the conditional so a shift does not need a branch around each lane.
    let select := if fits then s else
      {s with choose := fun test yes no => s!"vv_select({test}, {yes}, {no})"}
    let (expr, rest) := (choice select plan cap uses t a b).run live
    live := rest
    choices := choices.set! i expr
  return (live, choices)

/-- A sign-extended Int32 shifts to its sign for every Core count ≥ 32.
    Clamp the effective count before using the existing 32-bit signed helper. -/
private def shift32? (plan : Plan p) (node : Term) : Option (Value × UInt64) := do
  let .binary (.ashr .u64) a (.literal k) := node | none
  guard (plan.signed32 a)
  return (a,(min 31 (k.toNat % 64)).toUInt64)

def needsShift32 (plan : Plan p) : Bool :=
  (ranges? plan).isSome && plan.body.terms.any ((·.isSome) ∘ shift32? plan)

/-- Every integer up to twice the implicit leading bit is exact in binary64.
    Prefer a signed input when the proven nonnegative bound fits it. -/
def binary64Input? (upper : Nat) : Option WordRep :=
  if upper < 2^31 then some .signed32
  else if upper < UInt32.size then some .unsigned32
  else if upper ≤ 2 * IEEE.Precision.binary64.unit then some .word
  else none

private def narrow? (s : Syntax) (plan : Plan p) (cap : Value → Nat)
    (rep : WordRep) (node : Term) : Option String := do
  if let .scalar (.ofWord .binary64 a) := node then
    let repr ← binary64Input? (cap a)
    let ty := match repr with
      | .signed32 => "int32_t" | .unsigned32 => "uint32_t" | .word => "int64_t"
    return s.scalar (.ofWord .binary64 s!"(({ty})({s.value plan a}))")
  let .binary op a b := node | none
  if op matches .shr then
    guard (fitsShift32 cap a b)
    return C.binary op (low s plan a) (low s plan b)
  guard (rep != .word)
  match op with
  | .add | .sub | .mul | .band | .bor | .xor =>
    return C.binary op (low s plan a) (low s plan b)
  | .ashr .u64 =>
    let (v,k) ← shift32? plan node
    return s.binary (.ashr .u32) (low s plan v) (s.word (.lit k))
  | .ashr _ => return s.binary op (low s plan a) (low s plan b)
  | _ => none

/-- Add, subtract, multiply and bit operations compute the same low bits
    at either width. An arithmetic shift additionally needs a signed input
    bound. Other operations consume their original full-width operands. -/
def bind (ranges : Option WordRanges) (s : Syntax) (plan : Plan p) (cap : Value → Nat)
    (bounds : StoredWord.Bounds) (i : Nat) (node : Term) (choice : Option String) (minBits : Nat) : String :=
  let bits := max minBits (storageBits (StoredWord.decode bounds[i]!))
  let rep := ranges.elim .word fun rs => (Value.term i).wordRep rs
  let width := if rep == .signed32 then 32 else bits
  let expr := match choice.orElse (fun _ => narrow? s plan cap rep node) with
    | some short => short
    | none => s.expression plan bounds node
  s!"        const uint{width}_t lv{i} = {expr};"

end Vive.Core.Native.SignedLanes
