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
    let .scalar (.ofInt .binary64 ⟨false,.u64⟩ n) ← body.node? v | none
    return n
  let product (x y : Value) := do
    let .scalar (.binary .binary64 .div (.literal one) d) ← body.node? y | none
    guard (one == 0x3ff0000000000000)
    return (← word x, ← word d)
  match op with
  | .div => return (← word a, ← word b)
  | .mul => product a b <|> product b a
  | _ => none

/-- An all-or-none word mask either clears or preserves an FP encoding. -/
private def Plan.wholeMask (plan : Plan p) (v : Value) : Bool :=
  match plan.body.node? v with
  | some (.binary .sub x (.literal 1)) | some (.binary .sub (.literal 0) x) =>
    plan.wordCap x ≤ 1
  | _ => (v.range plan.ranges.get.facts).diameter ≤ 1

private def known (prec : IEEE.Precision) (facts : Array Bool) : Value → Bool
  | .input _ => false
  | .term i => facts[i]!
  | .literal raw =>
    let magnitude := raw.toNat % 2^(prec.width-1)
    magnitude == 0 || magnitude ≥ 2^prec.fractionBits

/-- Converted integers and ratios of words have nonzero magnitude at
    least 2^-64. A choice between two such encodings or a whole-word
    mask cannot introduce a subnormal. Share the forward pass across
    conversions in the same group. -/
private def Plan.nonSubnormal (plan : Plan p) (prec : IEEE.Precision) : Array Bool := Id.run do
  let mut facts := #[]
  for term in plan.body.terms do
    let proved := match term with
      | .scalar (.ofInt q ..) | .fromInt32 q .. => prec == q
      | .scalar (.binary .binary64 op a b) =>
        prec == .binary64 && (plan.body.unsignedRatio? op a b).isSome
      | .select _ a b => known prec facts a && known prec facts b
      | .binary .band a b =>
        (known prec facts a && plan.wholeMask b) || (known prec facts b && plan.wholeMask a)
      | _ => false
    facts := facts.push proved
  return facts

structure CastFacts where
  wide : Thunk (Array Bool)
  narrow : Thunk (Array Bool)

def Plan.castFacts (plan : Plan p) : CastFacts :=
  ⟨Thunk.mk fun _ => plan.nonSubnormal .binary64, Thunk.mk fun _ => plan.nonSubnormal .binary32⟩

/-- Both group schedules limit unsigned lanes to [0,2^63). The casts
    agree there on integer results, but can differ on subnormal flags. -/
def CastFacts.kind (facts : CastFacts) (prec : IEEE.Precision) (k : IEEE.Ambient.IntKind) (arg : Value) :=
  if k == .u64 && known prec (if prec == .binary64 then facts.wide else facts.narrow).get arg
  then IEEE.Ambient.IntKind.i64 else k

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
    | .scalar (.ofInt .binary64 ⟨false,.u64⟩ a) =>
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
          | .scalar (.ofInt .binary64 ⟨false,.u64⟩ d) | .fromInt32 .binary64 _ d => some d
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

private inductive Demand where
  | dead
  | operand
  | stored (view : Nat)
  deriving Inhabited

/-- Position of the last potentially refusing conversion with respect
    to the first observable floating operation in one lap. -/
inductive ConversionCheck where
  | none
  | beforeEffects
  | afterEffects
  deriving BEq

structure FloatingEffects where
  check : ConversionCheck := .none
  observe : Array Nat := #[]
  observeView : Option Nat := none

def FloatingEffects.mayRefuse (effects : FloatingEffects) := effects.check != .none

def FloatingEffects.staged (effects : FloatingEffects) : Bool :=
  effects.mayRefuse || !effects.observe.isEmpty

/-- Demand survives a mask that drops no bits, or a selection that preserves
    every number and rewrites only the representation of NaN. The latter
    has to examine this very arithmetic result to choose its output. -/
private def Plan.visibleOperand? (plan : Plan p) (node : Term) : Option Value := do
  if let .binary .band a (.literal mask) := node then
    guard ((mask &&& (mask + 1)) == 0 && plan.wordCap a ≤ mask.toNat)
    return a
  -- If the differing bits are all above the value's range, undoing
  -- either XOR mask recovers every significant bit of that value.
  if let .binary .xor v (.term i) := node then
    if let some (.select _ (.literal a) (.literal b)) := plan.body.terms[i]? then
      let bits := SSA.WordFacts.through (StoredWord.ceiling (plan.wordCap v))
      if ((a ^^^ b) &&& bits) == 0 then return v
  let choice ← plan.body.maskedChoice? node
  guard (choice.other == .term choice.term)
  let .scalar op ← plan.body.terms[choice.term]? | none
  let fmt ← op.arithmeticPrecision?
  guard (changesOnlyNaNs fmt choice.mask.toNat choice.limit.toNat choice.replacement.toNat)
  return .term choice.term

/-- A final store or an input to another status-changing operation is
    consumed each lap. A word expression may discard bits or select the
    other arm. A final register writeback observes only the last lap. -/
def Plan.floatingEffects (plan : Plan p) : FloatingEffects := Id.run do
  let body := plan.body
  unless body.terms.any Term.changesFPStatus do return {}
  let mut effects : FloatingEffects := {}
  let mut used := Array.replicate body.terms.size Demand.dead
  -- A single independent stream keeps each iteration's writes live until
  -- publication. In a record, skip fields that later writes might cover.
  if let #[store] := body.stores then
    if store.window.independentWrites then
      let mut first := store.window.last.endOffset
      for (span,value) in store.fields.toList.reverse do
        if span.endOffset ≤ first then used := Value.markTerm (.stored span.view) used value
        first := min first span.offset
  for n in [:body.terms.size] do
    let i := body.terms.size - 1 - n
    let node := body.terms[i]!
    if node.changesFPStatus then
      if effects.mayRefuse then effects := {effects with check := .afterEffects}
      else if plan.checkConversion node then effects := {effects with check := .beforeEffects}
      match used[i]! with
      | .dead => effects := {effects with observe := effects.observe.push i}
      | .stored view => effects := {effects with observeView := some view}
      | .operand => pure ()
      used := node.operands.foldl (Value.markTerm .operand) used
    else if !(used[i]! matches .dead) then
      if let some v := plan.visibleOperand? node then used := Value.markTerm used[i]! used v
  return effects

end Vive.Core.Loops.Lanes
