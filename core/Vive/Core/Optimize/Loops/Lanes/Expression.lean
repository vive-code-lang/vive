-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Widths
import Vive.Core.IR.Operands
import Vive.Core.SSA.WordFacts.Domain

namespace Vive.Core.Loops.Lanes

private def Body.push (b : Body) (t : Term) : Body :=
  let reads := if let .read s := t then b.reads.push s else b.reads
  { b with terms := b.terms.push t, reads
           covered := by
             intro s hit
             rcases Array.mem_push.mp hit with old | rfl
             · have := b.covered s old
               cases t <;> simp [reads,this]
             · simp [reads] }

/-- A helper sees either the original view or a window of constant length
whose origin advances with the lane. -/
inductive ViewBinding where
  | whole (home : Nat)
  | slice (start : Span) (bytes : Nat) (fits : start.offset + bytes < UInt64.size)

structure Lap where
  body : Body := {}
  frame : Array (Option Value)
  views : Array (Option ViewBinding)
  cursors : Array Nat
  mapperSteps : Nat
  /-- Limits of an already inspected term prefix. Helper expansion
      appends terms and forwards this prefix with the body. -/
  limits : StoredWord.Bounds := #[]
  /-- Signed bounds through the last narrowed ambient cast. -/
  ranges : WordRanges := {}

/-- Shared work allowance for interpreting helpers or branching on a stable
    input. A split also accounts for the frame it must keep for each arm. -/
@[inline] def Lap.allowance (size : Nat) := 64 + 4 * size

def Lap.withLimits (lap : Lap) : Lap :=
  {lap with limits := lap.body.upperWith (fun _ => StoredWord.wordMax) lap.limits}

def Lap.read (lap : Lap) : Arg → Option Value
  | .lit n => some (.literal n)
  | .reg i => lap.frame[i]?.join

def Lap.bind (lap : Lap) (slot : Nat) (v : Option Value) : Lap :=
  {lap with frame := lap.frame.set! slot v}

private def Body.negates (body : Body) (value base : Value) : Bool :=
  match body.node? value with
  | some (.binary .sub (.literal 0) x) => x == base
  | _ => false

/-- The selection preserves its source unless the masked field is below
    a threshold, in which case it retains the designated bits. -/
structure LowerMask where
  field : Nat
  raw : Value
  mask : UInt64
  limit : UInt64
  keep : Value

def Body.lowerMask? (body : Body) (i : Nat) : Option LowerMask := do
  let .select ⟨.lt,.term field,.literal low,true⟩ (.term clear) raw ← body.terms[i]? | none
  let .binary .band original (.literal mask) ← body.terms[field]? | none
  let .binary .band source keep ← body.terms[clear]? | none
  guard (original == raw && source == raw)
  return ⟨field,raw,mask,low,keep⟩

/-- Clearing bits only below a lower threshold preserves an upper
    comparison on the same masked source. Reuse its original mask. -/
private def Body.beforeLowerMask? (body : Body) (test : Test) : Option Test := do
  let ⟨.lt,.literal high,.term after,_⟩ := test | none
  let .binary .band (.term filtered) (.literal mask) ← body.terms[after]? | none
  let lower ← body.lowerMask? filtered
  guard (lower.mask == mask && lower.limit ≤ high)
  return {test with right := .term lower.field}

/-- A branch on the result of a comparison can directly select its
    operands. Interpret the two literal results in the outer test. -/
private def Body.originalTest? (body : Body) (t : Test) : Option Test := do
  let .literal n := t.right | none
  let .select test (.literal a) (.literal b) ← body.node? t.left | none
  let take := t.cmp.eval a n
  guard (take != t.cmp.eval b n)
  return {test with takeTrue := if take == t.takeTrue then test.takeTrue else !test.takeTrue}

/-- A window can discard some bits while preserving the answer to a zero
    test. Ask the word domain about each arm before joining them. -/
private def Body.windowSource? (b : Body) (v : Value) : Option Value := do
  let (field,mask) := match b.node? v with
    | some (.binary .band x (.literal m)) | some (.binary .band (.literal m) x) => (x,m)
    | _ => (v,SSA.WordFacts.all)
  let .binary .shr input count ← b.node? field | none
  let .select t (.literal yes) (.literal no) ← b.node? count | none
  let known (x : Value) : SSA.WordFacts.Known :=
    match x.literal?, b.node? x with
    | some n, _ => SSA.WordFacts.literal n
    | _, some term => SSA.WordFacts.interval 0 (StoredWord.ceiling (term.upperBound #[]))
    | _, _ => {}
  let arm (taken : Bool) (shift : UInt64) :=
    let facts := SSA.WordFacts.onArm (t.cmp.edge taken) t.left t.right input
      (known t.left) (known t.right) (known input)
    facts.preservesZero shift mask
  guard (arm t.takeTrue yes && arm (!t.takeTrue) no)
  return input

def Body.zeroTest (b : Body) (t : Test) : Test :=
  match t.cmp,t.left,t.right with
  | .eq,v,.literal 0 => {t with left := (b.windowSource? v).getD v}
  | .eq,.literal 0,v => {t with right := (b.windowSource? v).getD v}
  | _,_,_ => t

private def Body.flipMask? (body : Body) (value base : Value) : Option UInt64 := do
  match ← body.node? value with
  | .scalar (.neg p x) =>
    guard (x == base)
    return 1 <<< (p.width - 1).toUInt64
  | .binary .xor x (.literal mask) =>
    guard (x == base)
    return mask
  | _ => none

private def Body.negatedCarrier? (body : Body) (base wrapped : Value) : Option (Nat × Value) := do
  let .binary .band neg (.literal mask) ← body.node? wrapped | none
  guard (body.negates neg base)
  let width ← match mask.toNat with
    | 255 => some 8
    | 65535 => some 16
    | 4294967295 => some 32
    | _ => none
  return (width,base)

/-- Identify the carrier size and operand of min(x, (-x) & mask).
    Both the signed cast and its magnitude require x to fit that carrier. -/
def Body.carrierMagnitude? (body : Body) (t : Test) (a b : Value) : Option (Nat × Value) := do
  guard (t.isMinimum a b)
  body.negatedCarrier? a b <|> body.negatedCarrier? b a

private def Body.maskedWord? (body : Body) (x : Value) : Option Value := do
  let .binary .band v (.literal 0xffffffff) ← body.node? x | none
  return v

/-- Sign extension leaves the low 32 bits unchanged. -/
private def Body.beforeExtension? (body : Body) (x : Value) : Option Value := do
  if let some (.binary (.ashr .u32) v (.literal 0)) := body.node? x then return v
  let .binary .sub v delta ← body.node? x | none
  let .binary .add high other ← body.node? delta | none
  guard (high == other)
  let .binary .band _ (.literal 0x80000000) ← body.node? high | none
  return (body.maskedWord? v).getD v

private def Body.castInput? (body : Body) (raw : Value) : Option Value := do
  let x ← body.maskedWord? raw
  return (body.beforeExtension? x).getD x

private def Body.magnitude32? (body : Body) (v : Value) : Option Value := do
  let .select t a b ← body.node? v | none
  let (32,x) ← body.carrierMagnitude? t a b | none
  body.castInput? x

-- When a cast's sign agrees with that of the original integer, dropping it
-- and then restoring the integer's sign produces the same cast.
private def Body.restoredCast? (body : Body) (t : Test) (base : Value) (yes no : UInt64) : Option Value := do
  let .binary .band cast (.literal m) ← body.node? base | none
  let .fromInt32 p true input ← body.node? cast | none
  let .binary (.ashr .u32) x (.literal 0) ← body.node? input | none
  let raw ← body.castInput? t.right
  let sign := 1 <<< (p.width - 1).toUInt64
  guard (m == sign - 1 && t.cmp == .le && t.left == .literal 0x80000000 && raw == x)
  guard (if t.takeTrue then yes == sign && no == 0 else no == sign && yes == 0)
  return cast

private def Lap.append (lap : Lap) (term : Term) : Lap × Value :=
  let i := lap.body.terms.size
  ({lap with body := lap.body.push term}, .term i)

def Term.smallSignedShift : Term → Bool
  | .binary (.ashr .u8) .. | .binary (.ashr .u16) .. => true
  | _ => false

/-- Extend a complete small input at its own width. For a field within
    a wider value, extract the sign through the high bits of a dword. -/
private def Lap.signExtend (lap : Lap) (x : Value) (bits : Nat) : Lap × Value :=
  let bytes := match lap.body.node? x with
    | some (.read s) => s.layout.bytes
    | some (.gather _ layout _) => layout.bytes
    | _ => 0
  let w : IR.WordWidth := match bits, bytes with
    | 8, 1 => .u8 | 16, 2 => .u16 | _, _ => .u32
  let shift := w.bits - bits
  let k := Value.literal shift.toUInt64
  let (lap,v) := if shift == 0 then (lap,x) else lap.append (.binary .shl x k)
  lap.append (.binary (.ashr w) v k)

private structure CappedDistance where
  input : Value
  origin : Value
  delta : Value
  shift : Nat
  stop : Value

private def Body.shiftedDistance? (body : Body) (value stop : Value) : Option CappedDistance := do
  let .binary .shr delta (.literal n) ← body.node? value | none
  let .binary .sub x y ← body.node? delta | none
  return ⟨x,y,delta,n.toNat % 64,stop⟩

/-- For `min((x - y) >> k, n)`, the narrow result of an underflow
    is at least `n << k` if `y + (n << k) ≤ 2^width`.
    Clamp before shifting to keep the comparison and shift narrow. -/
private def Lap.distance (lap : Lap) (term : Term) (a b : Value) : Lap × Value := Id.run do
  let some ⟨x,y,delta,count,stop⟩ := lap.body.shiftedDistance? a b <|> lap.body.shiftedDistance? b a
    | return lap.append term
  let lap := lap.withLimits
  let upper := fun v : Value => v.capIn lap.limits []
  let threshold := upper stop <<< count
  let width := storageBits (max (upper x) (upper y + threshold - 1))
  unless width < storageBits (upper delta) do return lap.append term
  let mask := Value.literal (2^width - 1).toUInt64
  let (lap, low) := lap.append (.binary .band delta mask)
  let k := Value.literal count.toUInt64
  let (lap, bound) := match stop with
    | .literal _ => (lap, Value.literal threshold.toUInt64)
    | _ => lap.append (.binary .shl stop k)
  let (lap, clipped) := lap.append (.select ⟨.lt,low,bound,true⟩ low bound)
  return lap.append (.binary .shr clipped k)

/-- Finish inspecting the old graph before appending a selection.
    A reference to the old body would force a copy on each append. -/
private inductive Choice where
  | value (x : Value)
  | flip (mask : Term) (base : Value)
  | distance (term : Term)
  | term (node : Term)

private def Body.choose (body : Body) (t : Test) (yes no : Value) : Choice := Id.run do
  if yes == no then return .value yes
  if let some taken := t.constant? then return .value (if taken then yes else no)
  let t := body.zeroTest ((body.originalTest? t).getD t)
  -- Factor the common word out of a conditional bit flip.
  let flip := if let some m := body.flipMask? yes no then some (no,m,(0 : UInt64))
              else (body.flipMask? no yes).map fun m => (yes,0,m)
  if let some (base,yesMask,noMask) := flip then
    if let some cast := body.restoredCast? t base yesMask noMask then return .value cast
    return .flip (.select t (.literal yesMask) (.literal noMask)) base
  let term := Term.select ((body.beforeLowerMask? t).getD t) yes no
  if t.isMinimum yes no then
    if body.negates no yes then return .term (.magnitude yes)
    else if body.negates yes no then return .term (.magnitude no)
    else return .distance term
  else if t.cmp == .eq && t.right == .literal 0 then
    -- Selecting a word or its negation by the sign bit gives its magnitude.
    let bit := match body.node? t.left with
      | some (.binary .band bit (.literal 1)) => bit
      | _ => t.left
    if let some (.binary .shr x (.literal 63)) := body.node? bit then
      let (low, high) := if t.takeTrue then (yes,no) else (no,yes)
      if x == low && body.negates high x && (body.node? x).any Term.smallSignedShift then
        return .term (.magnitude x)
  return .term term

/-- Add one symbolic operation. Constant and identity copies retain
    their source value and need no node in the lane program. -/
def Lap.value (lap : Lap) (node : Term) : Lap × Value := Id.run do
  match node with
  | .scalar (.ofInt p ⟨false,.u64⟩ mag) =>
    if let some x := lap.body.magnitude32? mag then
      -- Fixed arithmetic rounds to nearest. The two signed casts are
      -- symmetric under negation and have the same inexact flag.
      let (lap,sx) := lap.signExtend x 32
      let (lap,cast) := lap.append (.fromInt32 p true sx)
      let sign := 1 <<< (p.width - 1).toUInt64
      return lap.append (.binary .band cast (.literal (sign - 1)))
  | .binary op (.literal x) (.literal y) => return (lap, .literal (op.eval x y))
  | .binary .shl shifted (.literal k) =>
    if let some (.binary .shr x (.literal count)) := lap.body.node? shifted then
      if k == count then
        return lap.append (.binary .band x (.literal ((~~~0) <<< k)))
  | .binary (.ashr .u64) shifted (.literal k) =>
    -- These matching shifts sign-extend the low 64 - k bits.
    if let some (.binary .shl x (.literal count)) := lap.body.node? shifted then
      if k == count && 32 ≤ k && k < 64 then
        return lap.signExtend x (64 - k.toNat)
  | .select t yes no =>
    match lap.body.choose t yes no with
    | .value x => return (lap,x)
    | .term node => return lap.append node
    | .distance term => return lap.distance term yes no
    | .flip mask base =>
      let (lap,k) := lap.append mask
      return lap.append (.binary .xor base k)
  | _ => pure ()
  return lap.append node

def Lap.term (lap : Lap) (slot : Nat) (node : Term) : Lap :=
  let (next,v) := lap.value node
  next.bind slot v

def Lap.test (lap : Lap) (test : Test) : Option Lap := do
  let t := lap.body.zeroTest test
  if let some holds := t.constant? then
    guard holds
    return lap
  return {lap with body := {lap.body with tests := lap.body.tests.push t}}

private def wrappingBin? : IntFn → Option Bin
  | .wrapAdd => some .add | .wrapSub => some .sub | .wrapMul => some .mul
  | .shl => some .shl | .shr => some .shr
  | _ => none

/-- A bit reinterpretation takes the low bits of the target type, then
    restores its canonical sign extension in the lane word. Arithmetic
    below operates on unsigned registers. -/
private def Lap.integer? (lap : Lap) (d : Nat) (op : IntOp) (a b : Arg) : Option Lap := do
  let x ← lap.read a
  if op.fn == .bits then
    let r := op.dst.rep
    if r.bits == 64 || (op.src.bits ≤ r.bits && op.src.signed == r.signed) then
      return lap.bind d x
    if r.signed then
      let (lap,v) := lap.signExtend x r.bits
      return lap.bind d v
    return lap.term d (.binary .band x (.literal (2^r.bits - 1 : Nat).toUInt64))
  guard (!op.src.signed && !op.dst.rep.signed)
  let y ← lap.read b
  let compare := fun c => lap.term d (.select ⟨c,x,y,true⟩ (.literal 1) (.literal 0))
  match op.fn with
  | .set => return lap.bind d x
  | .cast =>
    guard (op.dst.lo == 0)
    let v ← if op.src.upper ≤ op.dst.hi then pure lap else lap.test ⟨.le,x,.literal (intWord op.dst.hi),true⟩
    return v.bind d x
  | .add =>
    guard (op.dst == IntDomain.word)
    let (lap,sum) := lap.value (.binary .add x y)
    let lap ← lap.test ⟨.le,x,sum,true⟩
    return lap.bind d sum
  | .band => return lap.term d (.binary .band x y)
  | .bor => return lap.term d (.binary .bor x y)
  | .xor => return lap.term d (.binary .xor x y)
  | .eq => return compare .eq
  | .lt => return compare .lt
  | .le => return compare .le
  | _ =>
    let bin ← wrappingBin? op.fn
    let (lap,y) := if op.src.bits != 64 && (op.fn == .shl || op.fn == .shr) then
      lap.value (.binary .band y (.literal (op.src.bits - 1).toUInt64))
      else (lap,y)
    let (lap,v) := lap.value (.binary bin x y)
    if op.dst.rep.bits == 64 || op.fn == .shr then return lap.bind d v
    return lap.term d (.binary .band v (.literal (intWord op.dst.rep.upper)))

private def Lap.scalarOp (lap : Lap) (d : Nat) (op : ScalarInstr) : Option Lap := do
  let reg := fun i => lap.read (.reg i)
  match op with
  | .integer op a b => lap.integer? d op a b
  | .ofInt p r a =>
    let x ← lap.read a
    return lap.term d (if r.bits == 64 then .scalar (.ofInt p r x) else .fromInt32 p r.signed x)
  | .copy i | .wordOfOctet i | .wordOfBool i | .bits _ i =>
    return lap.bind d (← reg i)
  | .boolSet b => return lap.bind d (some (.literal (if b then 1 else 0)))
  | .boolXor a b => return lap.term d (.binary .xor (← reg a) (← reg b))
  | .octetOfWord w | .fromBits .binary32 w =>
    let limit := match op with | .octetOfWord _ => 255 | _ => 0xffffffff
    let value ← lap.read w
    let tested ← lap.test ⟨.le,value,.literal limit,true⟩
    return tested.bind d value
  | .fromBits .binary64 w => return lap.bind d (← lap.read w)
  | .project .. | .tag .. | .toInt .. => none
  | _ =>
    let typed ← op.traverse reg lap.read
    return lap.term d (.scalar typed)

def Lap.scalar (lap : Lap) (ty : Nat → Ty) : Op → Option Lap
  | .set d x => do return lap.bind d (← lap.read x)
  | .countZeros side d x => do return lap.term d (.zeros side (← lap.read x))
  | .bin op d x y => do
    return lap.term d (.binary op (← lap.read x) (← lap.read y))
  | .select cmp d x y a b => do
    return lap.term d (.select ⟨cmp,← lap.read x,← lap.read y,true⟩ (← lap.read a) (← lap.read b))
  | .scalar d op => lap.scalarOp d op
  | .move i d => do
    guard ((ty i).isScalar)
    let v ← lap.read (.reg i)
    return (lap.bind i none).bind d v
  | .clear i | .drop i => do
    guard ((ty i).isScalar)
    return lap.bind i none
  | _ => none

end Vive.Core.Loops.Lanes
