-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.LaneInputs
import Vive.Core.Native.LaneSchedule
import Vive.Core.Native.Scalar
import Vive.Core.Native.SignedLanes.Widths
import Vive.Core.WordNarrow.Shift
import Vive.Core.LowWord.Rules
import Vive.Core.CByteIO

namespace Vive.Core.Native.LoopLanes

open Loops.Lanes

/-- Casts speculated before validation need safe operands and a saved FP status. -/
def Grouping.speculativeCasts (g : Grouping) :=
  g.effects.mayRefuse && !(g.batch matches .checked _ | .guarded)

/-- The same expressions and captured operands feed preflight, the main
    group and any separately evaluated final lap. -/
structure Bindings (p : CheckedProc) extends LaneFrame p where
  schedule : Grouping
  inputs : LaneInputs
  paired : Bool
  narrow : Option WordRanges
  facts : CastFacts
  fields : Array (Span × Value)
  choiceBounds : Thunk StoredWord.Bounds

namespace Bindings

private def binary (s : Bindings p) (op : Bin) (x y : String) :=
  C.binary op s!"(uint64_t)({x})" s!"(uint64_t)({y})" s.namePrefix

/-- A signed byte or halfword returned by a shift already widens to a
    full word. Storing its low 32 bits would require restoring the sign again. -/
def representation (s : Bindings p) (i : Nat) : WordRep :=
  s.narrow.elim .word fun rs =>
    if (s.plan.body.terms[i]!).smallSignedShift then .word
    else (Value.term i).wordRep rs

/-- Toggling the sign bit then subtracting its weight gives an integer in
    [INT32_MIN, INT32_MAX]. The exact signed cast exposes a sign extension
    to the C compiler at full-word observations, including comparisons. -/
private def term (s : Bindings p) (i : Nat) : String :=
  let name := s!"lv{i}"
  if s.representation i == .signed32 then
    s!"((uint64_t)(int32_t)((int64_t)({name} ^ UINT32_C(0x80000000)) - INT64_C(0x80000000)))"
  else name

/-- An operation that can raise floating flags uses the captured environment. -/
def value (s : Bindings p) (v : Value) (floating := false) : String :=
  let word := if floating then s.inputs.word else s.arg
  match v with
  | .literal n => word (.lit n)
  | .input i =>
    let x := word (.reg i)
    if s.plan.cursors.contains i then "(" ++ s.binary .add x "lane" ++ ")" else x
  | .term i =>
    let x := s.term i
    if floating && LaneInputs.needsMix s.plan v then s!"VV_IEEE_MIX(lane_env, {x})" else x

def low (s : Bindings p) : Value → String
  | .term k => s!"((uint32_t)lv{k})"
  | v => s!"((uint32_t)({s.value v}))"

def shiftCap (cap : Value → Nat) : Value → Nat
  | .literal k => k.toNat % 64
  | v => cap v

def fitsShift32 (cap : Value → Nat) (a b : Value) :=
  WordNarrow.fitsShift32 (cap a) (shiftCap cap b)

private def uniform (cursors : Array Nat) : Value → Bool
  | .input i => !cursors.contains i
  | .literal _ => true
  | .term _ => false

private def narrowTo (width : Nat) (x : String) := s!"(uint{width}_t)({x})"

def test (s : Bindings p) (bounds : StoredWord.Bounds) (t : Test) : String :=
  let bits := fun v => storageBits (StoredWord.argBound bounds (Value.boundArg bounds v))
  let x := s.value t.left
  let y := s.value t.right
  let leftBits := bits t.left
  let rightBits := bits t.right
  let atWidth := fun width => C.compare t.cmp (narrowTo width x) (narrowTo width y)
  -- A uniform, full-width capture can be compared against narrow lanes in
  -- their native width. Its out-of-range case has one result for every lane.
  let pred := if (leftBits < rightBits && uniform s.plan.cursors t.right) ||
      (rightBits < leftBits && uniform s.plan.cursors t.left) then
    let width := min leftBits rightBits
    let cap := s.arg (.lit (UInt64.ofNat (2^width - 1)))
    let wide := if leftBits < rightBits then y else x
    let cmpLane := "(" ++ atWidth width ++ ")"
    if leftBits < rightBits && t.cmp != .eq then s!"({wide} > {cap} || {cmpLane})"
      else s!"({wide} <= {cap} && {cmpLane})"
  else if max leftBits rightBits < 64 then atWidth (max leftBits rightBits)
  else if s.plan.ranges.get.compare32 t then atWidth 32
  else C.compare t.cmp x y
  (if t.takeTrue then "(" else "!(") ++ pred ++ ")"

private def scalar (s : Bindings p) (cap : Value → Nat) (op : ScalarOp Value Value) : String := Id.run do
  let floating := op.arithmetic
  let v := fun x => s.value x floating
  if let .ofInt .binary64 ⟨false,.u64⟩ a := op then
    if let some rep := SignedLanes.binary64Input? (cap a) then
      let r : IntRep := match rep with
        | .signed32 => ⟨true,.u32⟩ | .unsigned32 => ⟨false,.u32⟩ | .word => ⟨true,.u64⟩
      return scalarExpression v v (.ofInt .binary64 r a)
  return scalarExpression v v op

/-- Modular operations compute the same low bits at either width.
    Shifts need bounds on their source and effective count. -/
private def operation (s : Bindings p) (cap : Value → Nat)
    (rep : WordRep) (op : Bin) (a b : Value) : String := Id.run do
  if ((op matches .shr) && fitsShift32 cap a b) || (rep != .word && LowWord.modular op) then
    return C.binary op (s.low a) (s.low b)
  if let .ashr w := op then
    if w.bits < 32 && s.narrow.any (fun rs => a.wordRep rs == .signed32) then
      return s!"(uint64_t)(int32_t){C.signedShiftName s.namePrefix w}((uint{w.bits}_t){s.low a}, {s.low b})"
    if rep != .word then
      if w != .u64 then return s.binary op (s.low a) (s.low b)
      if let some (v,k) := SignedLanes.shift32? s.plan (.binary op a b) then
        return s.binary (.ashr .u32) (s.low v) (s.arg (.lit k))
  return s.binary op (s.value a) (s.value b)

private def read (s : Bindings p) (layout : ByteLayout) (view : Nat) (i : String) :=
  if layout == .u8 then s!"(uint64_t){s.inputs.source view}[{i}]"
  else readValue layout s!"({s.inputs.source view} + {i})"

def expression? (s : Bindings p) (cap : Value → Nat) (bounds : StoredWord.Bounds)
    (rep : WordRep) : Term → Option String
  | .read span => some (s.read span.layout span.view (span.indexExpr s.arg (some "lane")))
  | .gather view layout index => some (s.read layout view (s.value index))
  | .extent v => some (s.toLaneFrame.extent v)
  | .imageRead .. => none
  | .fromInt32 p signed x => some (s.scalar cap (.ofInt p ⟨signed,.u32⟩ x))
  -- Auto-vectorization can move the cast before a select that
  -- discards signaling NaNs. Only the explicit lane form is safe.
  | .trunc _ .i32 _ | .trunc _ .u32 _ => none
  | .trunc p k v =>
    let x := s.value v true
    let arg := if s.schedule.speculativeCasts then s!"{LaneInputs.validTrunc p k x} ? {x} : 0" else x
    let signed := if s.facts.kind p k v == .u64 then "" else "(int64_t)"
    some s!"(uint64_t){signed}{p.cLoad arg}"
  | .scalar op => some (s.scalar cap op)
  | .binary op x y => some (s.operation cap rep op x y)
  | .zeros side x => some (C.countZeros side (s.plan.wordCap x < UInt32.size) (s.value x))
  | .magnitude x =>
    let word := s.value x
    let neg := s.binary .sub (s.arg (.lit 0)) word
    let project := if s.plan.signed32 x then narrowTo 32 else id
    let word := project word
    let neg := project neg
    some s!"{C.compare .le word neg} ? {word} : {neg}"
  | .select t a b => do
    if let some (bits,x) := s.plan.body.carrierMagnitude? t a b then
      if s.plan.wordCap x < 2^bits then
        let x := s.value x
        let sign := s!"(int64_t)(({x}) >> {bits - 1})"
        let signed := s!"(int{bits}_t)((int64_t)({x}) - ({sign} << {bits}))"
        return s!"({signed} < 0 ? -(int64_t){signed} : (int64_t){signed})"
    if let some taken := s.plan.decideTest? t then return s.value (if taken then a else b)
    return s!"{s.test bounds t} ? {s.value a} : {s.value b}"

end Bindings
end Vive.Core.Native.LoopLanes
