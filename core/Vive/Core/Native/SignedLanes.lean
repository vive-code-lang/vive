-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Render
import Vive.C.Word
import Vive.IEEE
import Vive.Core.WordNarrow.Shift
import Vive.Core.LowWordPlan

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

-- A single-use tree of this depth adds at most 15 binary operations to one C expression.
private def expressionDepth := 4

/-- Only the low 32 bits reach a narrow choice or mask. Wrapping arithmetic and
    bitwise operations need only those bits of their inputs. A logical
    right shift can bring higher bits down, so require a bounded input.
    Leave shared nodes, reads and floating operations at their definitions. -/
private def lowExpr (s : Syntax) (plan : Plan p) (cap : Value → Nat) (uses : Array Nat)
    (eligible : Nat → Bool) (depth : Nat) (keep : Bool) (v : Value) : StateM (Array Bool) (Option String) := do
  let depth + 1 := depth | return none
  let .term i := v | return none
  unless eligible i do return none
  let .binary op a b := plan.body.terms[i]! | return none
  let allowed : Bool := match op with
    | .shl => shiftCap cap b < 32
    | .shr => fitsShift32 cap a b
    | _ => LowWord.modular op
  unless allowed do return none
  -- If an ancestor remains live at full width, it still needs these inputs.
  let keep := keep || uses[i]! > 1
  unless keep do modify (·.set! i false)
  let x ← lowExpr s plan cap uses eligible depth keep a
  let y ← lowExpr s plan cap uses eligible depth keep b
  return some ("(" ++ C.binary op (x.getD (low s plan a)) (y.getD (low s plan b)) ++ ")")

/-- Compare at the compute width only when both full operands fit. -/
private def choice (s : Syntax) (plan : Plan p) (cap : Value → Nat) (uses : Array Nat)
    (t : Test) (a b : Value) : StateM (Array Bool) (Option String) := do
  let expr := lowExpr s plan cap uses (fun i => uses[i]! == 1) expressionDepth false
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

/-- A mask fitting 32 bits observes a modular predecessor only modulo
    2³² (LowWord.modular_congr, LowWord.mask_congr). Take either
    orientation of the mask. -/
private def masked? (cap : Value → Nat) (value mask : Value)
    : Option (Nat × Value) := do
  let .term k := value | none
  guard (cap mask < UInt32.size && cap value ≥ UInt32.size)
  return (k,mask)

/-- Fold low-word expressions into their observers. Keep terms that still
    have a full-word use, including the final values of a map. -/
def projections (s : Syntax) (plan : Plan p) (cap : Value → Nat) (used : Array Bool)
    (writes : Array (Nat × Value)) : Array Bool × Array (Option String) := Id.run do
  let bounds := plan.wordBounds.get
  let mut selections := #[]
  let mut masks := #[]
  for (node,i) in plan.body.terms.toList.zipIdx do
    unless used[i]! do continue
    match node with
    | .select t a b => selections := selections.push (i,t,a,b)
    | .binary .band a b =>
      if let some op := masked? cap a b <|> masked? cap b a then
        masks := masks.push (i,op)
    | _ => pure ()
  let mut folded := Array.replicate used.size none
  if selections.isEmpty && masks.isEmpty then return (used, folded)
  let mut uses := Array.replicate used.size 0
  let count := fun (ns : Array Nat) v => match v with
    | Value.term i => ns.set! i (ns[i]! + 1) | _ => ns
  let masked := masks.foldl (fun flags (_,i,_) => flags.set! i true) (Array.replicate used.size false)
  for node in plan.body.terms do uses := node.operands.foldl count uses
  for t in plan.body.tests do uses := count (count uses t.left) t.right
  for (_,v) in plan.body.fields do uses := count uses v
  for r in plan.reductions do uses := count uses r.value
  -- Direct maps can publish the final lap separately. Staged groups
  -- need the full values each time a group succeeds.
  let perLap? := if !masks.isEmpty && plan.fittedMap then some uses else none
  for (_,v) in writes do uses := count uses v
  let mut live := used
  for (i,t,a,b) in selections do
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
    folded := folded.set! i expr
  if masks.isEmpty then return (live, folded)
  let observers := perLap?.getD uses
  -- Keep the original chain when an interior word also feeds another
  -- computation. A narrow input can be shared at its existing width.
  let mut shared : Array Bool := Array.emptyWithCapacity used.size
  for node in plan.body.terms do
    let i := shared.size
    let inherited := fun v => match v with
      | Value.term j => shared[j]!
      | _ => false
    shared := shared.push (cap (.term i) ≥ UInt32.size &&
      (observers[i]! > 1 || node.operands.any inherited))
  for (i,k,mask) in masks do
    unless live[i]! do continue
    -- An earlier projection may have removed some of its operands.
    let eligible := fun j => !shared[j]! && folded[j]!.isNone && cap (.term j) ≥ UInt32.size
    let (result,rest) := (lowExpr s plan cap uses eligible expressionDepth false (.term k)).run live
    if let some expr := result then
      live := rest
      folded := folded.set! i (some (C.binary .band expr (low s plan mask)))
  return (live, folded)

/-- A sign-extended Int32 shifts to its sign for every Core count ≥ 32.
    Clamp the effective count before using the existing 32-bit signed helper. -/
private def shift32? (plan : Plan p) (node : Term) : Option (Value × UInt64) := do
  let .binary (.ashr .u64) a (.literal k) := node | none
  guard (plan.signed32 a)
  return (a,(min 31 (k.toNat % 64)).toUInt64)

/-- Lane expressions can introduce a signed extension or narrow a wider shift. -/
def needsShift32 (plan : Plan p) : Bool :=
  let narrow := Thunk.mk fun _ => (ranges? plan).isSome
  plan.body.terms.any fun node =>
    match node with
    | .binary (.ashr .u32) .. => true
    | .binary (.ashr .u64) .. => narrow.get && (shift32? plan node).isSome
    | _ => false

/-- Every integer up to twice the implicit leading bit is exact in binary64.
    Prefer a signed input when the proven nonnegative bound fits it. -/
def binary64Input? (upper : Nat) : Option WordRep :=
  if upper < 2^31 then some .signed32
  else if upper < UInt32.size then some .unsigned32
  else if upper ≤ binary64WordLimit then some .word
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
  if LowWord.modular op then return C.binary op (low s plan a) (low s plan b)
  match op with
  | .ashr .u64 =>
    let (v,k) ← shift32? plan node
    return s.binary (.ashr .u32) (low s plan v) (s.word (.lit k))
  | .ashr _ => return s.binary op (low s plan a) (low s plan b)
  | _ => none

/-- Add, subtract, multiply and bit operations compute the same low bits
    at either width. An arithmetic shift additionally needs a signed input
    bound. Other operations consume their original full-width operands. -/
def bind? (ranges : Option WordRanges) (s : Syntax) (plan : Plan p) (cap : Value → Nat)
    (bounds : StoredWord.Bounds) (i : Nat) (node : Term) (folded : Option String) (minBits : Nat) : Option String := do
  let bits := max minBits (storageBits (StoredWord.decode bounds[i]!))
  let rep := ranges.elim .word fun rs => (Value.term i).wordRep rs
  let width := if rep == .signed32 then 32 else bits
  let expr ← folded.orElse fun _ => (narrow? s plan cap rep node).orElse fun _ => s.expression? plan bounds node
  let stored := if width < bits then s!"(uint{width}_t)({expr})" else expr
  return s!"        const uint{width}_t lv{i} = {stored};"

end Vive.Core.Native.SignedLanes
