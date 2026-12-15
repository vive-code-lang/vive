-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array
import Vive.IEEE.Bits
import Vive.Core.Optimize.Loops.Lanes.Terms

namespace Vive.Core.Loops.Lanes

/-- An input in this list forces a nonfinite result at the same precision.
    Division by infinity can produce a finite zero, so only the numerator
    supplies a dependency. -/
def nonfiniteInputs? (precision : IEEE.Precision) : ScalarOp V W → Option (List V)
  | .sqrt p x => if p == precision then some [x] else none
  | .binary p op x y =>
    if p != precision then none else
    match op with
    | .add | .mul => some [x,y]
    | .sub | .div => some [x]
  | .fma p x y z => if p == precision then some [x,y,z] else none
  | _ => none

structure NonfiniteStep where
  result : Nat
  parents : List Nat

def Term.nonfiniteStep? (term : Term) (i : Nat) (precision : IEEE.Precision) :
    Option NonfiniteStep := do
  let .scalar op := term | none
  let inputs ← nonfiniteInputs? precision op
  return ⟨i,inputs.filterMap fun | .term n => some n | _ => none⟩

def Body.nonfiniteSteps (body : Body) (used : Array Bool) (precision : IEEE.Precision) :
    List NonfiniteStep := Analysis.Indexed.filterMapArray body.terms fun i term =>
  if used[i]! then term.nonfiniteStep? i precision else none

structure NonfiniteFrontier where
  tests : Std.HashSet Nat := {}
  covered : Std.HashSet Nat := {}
  deriving Inhabited

def NonfiniteStep.prepend (s : NonfiniteStep) (later : NonfiniteFrontier) : NonfiniteFrontier :=
  let tests := if s.result ∈ later.covered then later.tests else later.tests.insert s.result
  ⟨tests,s.parents.foldl (·.insert ·) (later.covered.insert s.result)⟩

/-- A checked floating-to-integer conversion replays if its input at
    this precision is nonfinite. Record the operand already tested. -/
def Term.truncationInput? (term : Term) (p : IEEE.Precision) : Option Nat :=
  match term with
  | .trunc q _ (.term i) => if p == q then some i else none
  | _ => none

def Body.truncationInputs (body : Body) (used : Array Bool) (p : IEEE.Precision) :=
  Analysis.Indexed.filterMapArray body.terms fun i term =>
    if used[i]! then term.truncationInput? p else none

/-- A used operation needs a replay predicate unless a later predicate already
    covers it through an IEEE dependency. The integer DAG and its uses are kept. -/
def Body.nonfiniteChecks (body : Body) (used : Array Bool) (precision := IEEE.Precision.binary32) :
    Array Bool :=
  let frontier := (body.nonfiniteSteps used precision).foldr NonfiniteStep.prepend {}
  let tests := (body.truncationInputs used precision).foldl (fun set i => set.erase i) frontier.tests
  Array.ofFn fun i : Fin body.terms.size => tests.contains i.val

def Term.binaryAt (p : IEEE.Precision) : Term → Bool
  | .scalar (.binary q ..) => q == p
  | _ => false

def Term.binary32 := Term.binaryAt .binary32

def quietMask : IEEE.Precision → UInt64
  | .binary32 => 0x7fc00000
  | .binary64 => 0x7ff8000000000000

/-- A masked threshold above infinity may change only the NaN encoding. -/
def changesOnlyNaNs (p : IEEE.Precision) (mask limit replacement : Nat) : Bool :=
  let sign := 2 ^ (p.width - 1)
  let infinity := (IEEE.infinity p false).toNat
  decide (mask < sign ∧ infinity ≤ limit ∧ replacement < 2 ^ p.width ∧
    infinity < replacement % sign)

/-- A same-precision arithmetic result. An intervening mask must either
    preserve the quiet NaN class or forward the entire quiet NaN word. -/
inductive BinaryInput (body : Body) (p : IEEE.Precision) : Nat → Prop where
  | result (slot : body.terms[i]? = some (.scalar (.binary p op a b))) :
      BinaryInput body p i
  | band (source : BinaryInput body p j) (earlier : j < i)
      (slot : body.terms[i]? = some (.binary .band (.term j) (.literal m)))
      (keeps : quietMask p &&& m = quietMask p) : BinaryInput body p i
  | masked (source : BinaryInput body p j) (earlier : j < i)
      (left : body.terms[x]? = some (.binary .band (.term j) (.literal m)))
      (yes : body.terms[y]? = some (.binary .band (.term j) (.literal d)))
      (slot : body.terms[i]? = some (.select ⟨.lt,.term x,.literal t,true⟩ (.term y) (.term j)))
      (keeps : t ≤ quietMask p &&& m) : BinaryInput body p i

def Body.binaryInput? (body : Body) (p : IEEE.Precision) (i : Nat) : Option (PLift (BinaryInput body p i)) :=
  match h : body.terms[i]? with
  | some (.scalar (.binary q ..)) =>
    if same : q = p then some ⟨.result (same ▸ h)⟩ else none
  | some (.binary .band (.term j) (.literal m)) =>
    if ok : j < i ∧ quietMask p &&& m = quietMask p then
      (body.binaryInput? p j).map fun src => ⟨.band src.down ok.1 h ok.2⟩
    else none
  | some (.select ⟨.lt,.term x,.literal t,true⟩ (.term y) (.term j)) =>
    match hx : body.terms[x]?, hy : body.terms[y]? with
    | some (.binary .band (.term a) (.literal m)), some (.binary .band (.term b) (.literal d)) =>
      if ok : j < i ∧ a = j ∧ b = j ∧ t ≤ quietMask p &&& m then
        (body.binaryInput? p j).map fun src =>
          ⟨.masked (d := d) src.down ok.1 (by simpa [ok.2.1] using hx) (by simpa [ok.2.2.1] using hy) h ok.2.2.2⟩
      else none
    | _, _ => none
  | _ => none
termination_by i

def Term.directInputs (t : Term) (body : Body) (p : IEEE.Precision) (free : Array Bool) : Bool :=
  t.operands.all fun
    | .term i => free[i]? == some true ||
        (t.binaryAt p && i < free.size && (body.binaryInput? p i).isSome)
    | _ => true

def Body.binaryPrecision (body : Body) : IEEE.Precision :=
  if body.terms.any Term.binary32 then .binary32 else .binary64

/-- A basic result can directly feed another basic operation at the same precision.
    A word calculation feeding arithmetic must be status-free or preserve
    the quiet NaN class produced by its sole arithmetic source. -/
def Body.directBinary (body : Body) : Bool :=
  go body.binaryPrecision #[]
where
  go (p : IEEE.Precision) (free : Array Bool) : Bool :=
    if h : free.size < body.terms.size then
      let t := body.terms[free.size]
      let inputs := t.directInputs body p free
      (!t.changesFPStatus || (t.binaryAt p && inputs)) &&
        go p (free.push (!t.changesFPStatus && inputs))
    else true
  termination_by body.terms.size - free.size

/-- Unnormalized NaN payloads that can affect one term. After two
    distinct origins meet, keep that value conservative. -/
inductive PayloadOrigins where
  | clean
  | one (origin : Nat)
  | many
  deriving Inhabited, DecidableEq

def PayloadOrigins.join : PayloadOrigins → PayloadOrigins → PayloadOrigins
  | .clean, rhs | rhs, .clean => rhs
  | .one i, .one j => if i == j then .one i else .many
  | _, _ => .many

def PayloadOrigins.overwrite : PayloadOrigins → PayloadOrigins → PayloadOrigins
  | .one i, .one j => if i == j then .clean else .one i
  | current, _ => current

/-- One unconditional test of a word's bits. Payload selection and
    floating status ask different questions about the same test. -/
structure MaskedChoice where
  term : Nat
  mask : UInt64
  limit : UInt64
  replacement : UInt64
  other : Value

def Body.maskedChoice? (body : Body) (t : Term) : Option MaskedChoice := do
  let .select ⟨.lt, .literal limit, .term m, true⟩ (.literal replacement) other := t | none
  let .binary .band (.term term) (.literal mask) ← body.terms[m]? | none
  return { term, mask, limit, replacement, other }

/-- Does the choice replace every possible quiet arithmetic NaN? -/
private def Body.overwritesNaN? (body : Body) (precision : IEEE.Precision) (t : Term) : Option Nat := do
  let r ← body.maskedChoice? t
  guard (r.limit < (quietMask precision &&& r.mask) && (body.binaryInput? precision r.term).isSome)
  return r.term

/-- An arithmetic NaN can carry either operand's payload. Follow its
    uses up to the stores and frame writebacks. In a direct binary chain
    each new arithmetic result has its own possible quiet payload. -/
def Body.normalizesPayloads (body : Body) (writes : Array (Nat × Value)) (live : Nat → Bool) : Bool := Id.run do
  if !body.directBinary then return false
  let precision := body.binaryPrecision
  let mut payloads : Array PayloadOrigins := #[]
  let origins (terms : Array PayloadOrigins) : Value → PayloadOrigins
    | .term i => terms[i]!
    | _ => .clean
  for t in body.terms do
    if t matches .scalar (.binary ..) then
      payloads := payloads.push (.one payloads.size)
    else
      let mut inherited := t.operands.foldl (fun current v => current.join (origins payloads v)) PayloadOrigins.clean
      if let some n := body.overwritesNaN? precision t then
        inherited := inherited.overwrite payloads[n]!
      payloads := payloads.push inherited
  let exact := fun v => origins payloads v == .clean
  return body.fields.all (exact ·.2) &&
    writes.all (fun (slot,v) => !live slot || exact v)

end Vive.Core.Loops.Lanes
