-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Body

namespace Vive.Core.Loops.Lanes

/-- Each test requests scalar replay before the first floating operation. -/
structure ConversionPreflight where
  first : Nat
  tests : Array Test
  exactWords : Bool

/-- Endpoints ±2^power are representable under every rounding mode. -/
private structure Magnitude where
  power : Nat
  nonnegative : Bool

private def bitsFor (n : Nat) := if n ≤ 1 then 0 else (n - 1).log2 + 1

private def Magnitude.operand? (ranges : Array (Option Magnitude)) : Value → Option Magnitude
  | .term i => ranges[i]!
  | .literal raw => do
    let .finite neg m e := IEEE.decode .binary64 raw.toBitVec | none
    let power := (Int.ofNat (bitsFor m) + e).toNat
    guard (power < 63)
    return ⟨power, !neg || m == 0⟩
  | .input _ => none

private def Magnitude.binary (op : IEEE.Binary) (x y : Magnitude) : Magnitude :=
  let positive := x.nonnegative && y.nonnegative
  match op with
  | .add => ⟨max x.power y.power + 1, positive⟩
  | .sub => ⟨max x.power y.power + (if positive then 0 else 1), false⟩
  | .mul => ⟨x.power + y.power, positive⟩
  | .div => ⟨x.power, positive⟩  -- Requires a divisor of magnitude at least one.

/-- Select a cached numerator bound when the small divisor decides its arm. -/
private def Plan.smallDivisorCap (plan : Plan p) (n d : Value) : Nat := Id.run do
  let cap (v : Value) := if v == d then 3 else plan.wordCap v
  let some (.select test yes no) := plan.body.node? n | return cap n
  let some b := test.decideWith? cap | return cap n
  return cap (if b then yes else no)

private def Body.unsignedRatio? (body : Body) (op : IEEE.Binary) (a b : Value) : Option (Value × Value) := do
  let word (v : Value) := do
    let .scalar (.ofWord .binary64 n) ← body.node? v | none
    return n
  let product (x y : Value) := do
    let .scalar (.binary .binary64 .div (.literal one) d) ← body.node? y | none
    guard (one == 0x3ff0000000000000)
    return (← word x, ← word d)
  match op with
  | .div => return (← word a, ← word b)
  | .mul => product a b <|> product b a
  | _ => none

/-- Below 2^63, a signed cast can still differ from an unsigned cast
    on a subnormal input. A converted integer or ratio of words has
    nonzero magnitude at least 2^-64. Both group schedules check the
    upper bound and exclude invalid conversions before publication. -/
def Body.castKind (body : Body) (p : IEEE.Precision) (kind : IEEE.Ambient.IntKind)
    (arg : Value) : IEEE.Ambient.IntKind :=
  if kind != .u64 then kind else
  match body.node? arg with
  | some (.scalar (.ofWord q _)) | some (.fromInt32 q ..) => if p == q then .i64 else kind
  | some (.scalar (.binary .binary64 op a b)) =>
    if p == .binary64 && (body.unsignedRatio? op a b).isSome then .i64 else kind
  | _ => kind

private def available (first : Nat) : Value → Bool
  | .term j => j < first
  | _ => true

/-- Infer bounds on binary64 terms in definition order. Only integers
    available before the first floating effect can be tested dynamically.
    A later integer can still be used with a proved bound, for example
    a masked remainder formed from an earlier truncation. -/
private def Plan.floatPreflight? (plan : Plan p) (full : Bool) (used : Array Bool)
    (writes : Array (Nat × Value)) : Option ConversionPreflight := do
  let terms := plan.body.terms
  let floating : Value → Bool := fun v =>
    if let .term j := v then terms[j]! matches .scalar _ | .fromInt32 .. else false
  guard (!(writes.any (floating ∘ Prod.snd) || plan.body.fields.any (floating ∘ Prod.snd)))
  let mut ranges := Array.replicate terms.size none
  let mut first := terms.size
  let mut tests := #[]
  for h : i in [:terms.size] do
    unless used[i]! do continue
    let t := terms[i]
    if t.changesFPStatus then first := min first i
    match t with
    | .scalar (.ofWord .binary64 a) =>
      guard (!floating a)
      let cap := plan.wordCap a
      if !full && cap > binary64WordLimit then
        guard (available first a)
        tests := tests.push ⟨.lt, .literal binary64WordLimit.toUInt64, a, true⟩
      ranges := ranges.set! i (some ⟨bitsFor (if full then cap else min cap binary64WordLimit), true⟩)
    | .fromInt32 .binary64 signed a =>
      guard (!floating a && plan.fitsInt32 signed a)
      let cap := if signed then (a.range plan.ranges.get.facts).radius else plan.wordCap a
      let positive := !signed || plan.wordCap a < 2^31
      ranges := ranges.set! i (some ⟨bitsFor cap, positive⟩)
    | .scalar (.binary .binary64 op a b) =>
      let mut bound := Magnitude.binary op (← Magnitude.operand? ranges a) (← Magnitude.operand? ranges b)
      if bound.power ≥ 63 then
        guard full
        let (n,d) ← plan.body.unsignedRatio? op a b
        -- d ≥ 4 gives n/d ≤ 2^62 since n rounds to at most 2^64
        -- and 1/d rounds to at most 1/4. For 0 < d < 4, bound n.
        guard (plan.smallDivisorCap n d ≤ 2^62)
        bound := ⟨62,true⟩
      if op matches .div then
        -- An integer denominator has magnitude at least one unless zero.
        let .term j := b | none
        let d ← match terms[j]! with
          | .scalar (.ofWord .binary64 d) | .fromInt32 .binary64 _ d => some d
          | _ => none
        guard (available first d)
        tests := tests.push (plan.body.zeroTest ⟨.eq, d, .literal 0, true⟩)
      ranges := ranges.set! i (some bound)
    | .trunc .binary64 kind x =>
      let bound ← Magnitude.operand? ranges x
      guard (bound.power < min kind.power 63 && (kind.signed || bound.nonnegative))
    | .scalar _ | .fromInt32 .. | .trunc .. => none
    | other => guard (!(other.operands.any floating))
  return ⟨first, tests, !full⟩

/-- Ambient conversions can round the full unsigned word. Retain the
    narrower input preflight when the wider bound would require a cast check. -/
def Plan.conversionPreflight? (plan : Plan p) (used : Array Bool)
    (writes : Array (Nat × Value)) : Option ConversionPreflight := do
  guard (plan.body.terms.any (· matches .trunc .binary64 ..))
  if plan.body.ambient then
    plan.floatPreflight? true used writes <|> plan.floatPreflight? false used writes
  else plan.floatPreflight? false used writes

end Vive.Core.Loops.Lanes
