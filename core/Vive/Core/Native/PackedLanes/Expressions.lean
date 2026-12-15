-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.LaneAccess
import Vive.Core.Native.LaneInputs
import Vive.Core.Native.SignedLanes.Widths
import Vive.Core.Optimize.Loops.Lanes.Prefix
import Vive.C.Word

/-! Render packed values at the width of the consuming operation. -/
namespace Vive.Core.Native.PackedLanes

open Loops.Lanes

def ctype (r : WordRep) := if r == .word then "vv_ieee_lane_words" else "vv_ieee_lane_u32"

def convert (x ty : String) := s!"__builtin_convertvector({x}, {ty})"

def literal (repr : WordRep) (x : String) :=
  let scalar := if repr == .word then "uint64_t" else "uint32_t"
  s!"(({ctype repr})({scalar})({x}))"

/-- Sign-extend narrow signed inputs when the consumer needs a full word.
    Signed and unsigned narrow values share the same unsigned C carrier. -/
def inWidth (frame : LaneFrame p) (r : WordRep) (v : Value) : String :=
  let original := frame.plan.laneRep v
  let x := match v with
    | .term i => s!"lv{i}"
    | .literal n => literal original (frame.arg (.lit n))
    | .input i =>
      let base := literal original (frame.arg (.reg i))
      if frame.plan.cursors.contains i then
        s!"({base} + {convert "vv_ieee_lane_offsets" (ctype original)})"
      else base
  if (r == .word) == (original == .word) then x
  else if original == .signed32 then convert s!"((vv_ieee_lane_i32){x})" (ctype r)
  else convert x (ctype r)

def compare (frame : LaneFrame p) (test : Test) (r : WordRep) : String := Id.run do
  let plan := frame.plan
  if let some cut := test.prefix? plan.counter plan.cursors then
    let bound := s!"vv_ieee_lane_prefix({frame.arg (.reg plan.counter)}, {frame.arg cut.bound}, {cut.inclusive})"
    let offsets := convert "vv_ieee_lane_offsets" "vv_ieee_lane_u32"
    let pred := s!"({offsets} < (vv_ieee_lane_u32){bound})"
    return convert (if cut.inside then pred else "!" ++ pred) (ctype r)
  let narrow := plan.ranges.get.compare32 test
  let width := if narrow then WordRep.unsigned32 else .word
  let pred := "(" ++ C.compare test.cmp (inWidth frame width test.left) (inWidth frame width test.right) ++ ")"
  return convert (if test.takeTrue then pred else "!" ++ pred) (ctype r)

def floatType (p : IEEE.Precision) :=
  if p == .binary32 then "vv_ieee_lane_floats" else "vv_ieee_lane_doubles"

def bitWidth (p : IEEE.Precision) : WordRep :=
  if p == .binary32 then .unsigned32 else .word

def bits (p : IEEE.Precision) (value : String) := s!"(({ctype (bitWidth p)})({value}))"

def integerBits (p : IEEE.Precision) (value : String) (clearSign := false) : String :=
  let result := bits p (convert value (floatType p))
  if clearSign then s!"({result} & VV_IEEE_UNSIGNED_MASK({p.width}))" else result

def floatingWord (frame : LaneFrame p) (w : WordRep) (v : Value) :=
  let x := inWidth frame w v
  if LaneInputs.needsMix frame.plan v then s!"({x} ^ {literal w "packed_env"})" else x

private def scalar? (frame : LaneFrame p) (exactWords : Bool) (op : ScalarOp Value Value) : Option String :=
  let plan := frame.plan
  let word := floatingWord frame
  let f := fun p v => s!"(({floatType p})({word (bitWidth p) v}))"
  match op with
  | .ofInt .binary64 ⟨true,.u64⟩ a =>
    some (integerBits .binary64 s!"((vv_ieee_lane_i64){word .word a})")
  | .ofInt .binary64 ⟨false,.u64⟩ a => do
    let cap := plan.wordCap a
    let some repr := SignedLanes.binary64Input? (if exactWords then min cap binary64WordLimit else cap) | do
      guard plan.body.ambient
      return integerBits .binary64 (word .word a) true
    let v := word repr a
    let value := match repr with
      | .signed32 => s!"((vv_ieee_lane_i32){v})"
      | .unsigned32 => v
      | .word => s!"((vv_ieee_lane_i64){v})"
    return integerBits .binary64 value (plan.body.ambient && repr == .unsigned32)
  | .ofInt .binary32 ⟨signed,.u64⟩ a =>
    if plan.fitsInt32 signed a then
      let raw := word .unsigned32 a
      let x := if signed then s!"((vv_ieee_lane_i32){raw})" else raw
      some (integerBits .binary32 x (plan.body.ambient && !signed))
    else
      let raw := word .word a
      let x := if signed then s!"(vv_ieee_lane_i64){raw}" else raw
      some s!"vv_ieee_lane_word_bits32({x})"
  | .neg .binary32 a => some s!"({inWidth frame .unsigned32 a} ^ UINT32_C(0x80000000))"
  | .convert p q a => some (bits q (convert (f p a) (floatType q)))
  | .sqrt p a =>
    let root := if p == .binary32 then "vv_ieee_lane_sqrt" else "vv_ieee_lane_sqrt64"
    some (bits p s!"{root}({f p a})")
  | .binary p op a b => some (bits p s!"({f p a} {op.symbol} {f p b})")
  | .fma p a b c => some (bits p s!"__builtin_elementwise_fma({f p a}, {f p b}, {f p c})")
  | _ => none

private def supportsBinary (r : WordRep) (op : Bin) (b : Value) : Bool :=
  match op with
  | .add | .sub | .mul | .band | .bor | .xor | .shl | .shr => true
  | .ashr w => w.bits ≤ 32 && (b matches .literal _) && r == .signed32
  | _ => false

def needsWordLiteral (plan : Plan p) (used : Array Bool) : Bool := Id.run do
  for i in [:plan.body.terms.size] do
    if let .binary op _ b := plan.body.terms[i]! then
      if used[i]! && !supportsBinary (plan.laneRep (.term i)) op b then return true
  return false

private def binary? (frame : LaneFrame p) (r : WordRep) (op : Bin) (a b : Value) : Option String := do
  let plan := frame.plan
  guard (supportsBinary r op b)
  -- Toggling the remaining sign bit, then subtracting its weight,
  -- extends the logically shifted field within its unsigned carrier.
  if let .ashr w := op then
    let .literal n := b | none
    let raw := inWidth frame .unsigned32 a
    let shift := n.toNat % w.bits
    if w == .u32 && shift == 0 then return raw
    let raw := if w == .u32 then raw else s!"({raw} & UINT32_C({2^w.bits-1}))"
    let sign := s!"UINT32_C({2^(w.bits-1-shift)})"
    return s!"((({raw} >> {shift}) ^ {sign}) - {sign})"
  let atWidth := inWidth frame
  let leftShift := op matches .shl
  let rightShift := op matches .shr
  if r != .word && (leftShift || rightShift) then
    -- The low 32 bits of a full-width logical right shift can depend on high bits.
    if rightShift && plan.laneRep a != .unsigned32 then
      return convert ("(" ++ C.binary op (atWidth .word a) (atWidth .word b) ++ ")") (ctype r)
    let sym := if leftShift then "<<" else ">>"
    let count := atWidth .unsigned32 b
    let shifted := s!"({atWidth .unsigned32 a} {sym} ({count} & 31))"
    let small : Bool := match b with | .literal n => n.toNat % 64 < 32 | _ => plan.wordCap b ≤ 31
    if small then return shifted
    return s!"(({count} & 63) < 32 ? {shifted} : (vv_ieee_lane_u32)0)"
  return "(" ++ C.binary op (atWidth r a) (atWidth r b) ++ ")"

def expression? (frame : LaneFrame p) (exactWords : Bool)
    (r : WordRep) : Term → Option String
  | .imageRead .. | .read _ | .gather .. | .zeros .. | .trunc .. | .fromInt32 .. => none
  | .extent v => some (literal r (frame.place v ++ ".len"))
  | .scalar op => scalar? frame exactWords op
  | .select t yes no => do
    if let some taken := frame.plan.decideTest? t then
      return inWidth frame r (if taken then yes else no)
    -- A narrowed result may depend on comparing wider Core words.
    if r == .word || frame.plan.ranges.get.compare32 t then
      if let some value := t.cExtremum? yes no (ctype r) (inWidth frame r) then return value
    return s!"({compare frame t r} ? {inWidth frame r yes} : {inWidth frame r no})"
  | .magnitude x =>
    if frame.plan.wordCap x < 2^63 then some (inWidth frame r x)
    else
      let width := if frame.plan.signed32 x then WordRep.unsigned32 else .word
      let a := inWidth frame width x
      let neg := s!"((({ctype width})0) - {a})"
      some (convert s!"({a} <= {neg} ? {a} : {neg})" (ctype r))
  | .binary op a b => binary? frame r op a b

end Vive.Core.Native.PackedLanes
