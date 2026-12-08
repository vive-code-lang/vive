-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Body

namespace Vive.Core.Loops.Lanes

/-- The unsigned minimum of x and its wrapping negation in a
    narrow carrier is the magnitude of its signed interpretation. -/
private def Plan.carrierMagnitude? (plan : Plan p) (base wrapped : Value) : Option (Nat × Value) := do
  let .term i := wrapped | none
  let .binary .band (.term j) (.literal mask) ← plan.body.terms[i]? | none
  let .binary .sub (.literal 0) x ← plan.body.terms[j]? | none
  guard (base == x && plan.wordCap base ≤ mask.toNat)
  let width ← match mask.toNat with
    | 255 => some 8
    | 65535 => some 16
    | 4294967295 => some 32
    | _ => none
  return (width,base)

/-- Only target spelling varies. Both backends consume the same operands,
original-width arithmetic, acceptance tests, and lane numbering. -/
structure Syntax where
  word : Arg → String
  zeros : BitEnd → Bool → String → String
  binary : Bin → String → String → String
  compare : Cmp → String → String → String
  choose : String → String → String → String
  narrow : Nat → String → String
  magnitude? : Nat → String → Option String := fun _ _ => none
  read : ByteLayout → Nat → String → String
  fromInt32 : IEEE.Precision → Bool → String → String
  truncWord : IEEE.Precision → String → String
  scalar : ScalarOp String String → String
  extent : Nat → String
  /-- A full Core word reconstructed from the storage chosen for a DAG node. -/
  term : Nat → String := fun i => s!"lv{i}"

def Syntax.index (s : Syntax) (span : Span) (lane : Option String) : String :=
  span.indexExpr s.word lane

def Syntax.value (s : Syntax) (plan : Plan p) : Value → String
  | .literal n => s.word (.lit n)
  | .input i =>
    let word := s.word (.reg i)
    if plan.cursors.contains i then "(" ++ s.binary .add word "lane" ++ ")" else word
  | .term k => s.term k

private def uniform (cursors : Array Nat) : Value → Bool
  | .input i => !cursors.contains i
  | .literal _ => true
  | .term _ => false

private def ordered : Cmp → Bool
  | .eq => false
  | .lt | .le => true

def Syntax.test (s : Syntax) (plan : Plan p) (bounds : StoredWord.Bounds) (t : Test) : String :=
  let bits := fun v => storageBits (StoredWord.argBound bounds (Value.boundArg bounds v))
  let x := s.value plan t.left
  let y := s.value plan t.right
  let leftBits := bits t.left
  let rightBits := bits t.right
  -- A uniform, full-width capture can be compared against narrow lanes in
  -- their native width. Its out-of-range case has one result for every lane.
  let pred := if (leftBits < rightBits && uniform plan.cursors t.right) ||
      (rightBits < leftBits && uniform plan.cursors t.left) then
    let width := min leftBits rightBits
    let cap := s.word (.lit (UInt64.ofNat (2^width - 1)))
    let wide := if leftBits < rightBits then y else x
    let cmpLane := "(" ++ s.compare t.cmp (s.narrow width x) (s.narrow width y) ++ ")"
    if leftBits < rightBits && ordered t.cmp then s!"({wide} > {cap} || {cmpLane})"
      else s!"({wide} <= {cap} && {cmpLane})"
  else if max leftBits rightBits < 64 then
    s.compare t.cmp (s.narrow (max leftBits rightBits) x) (s.narrow (max leftBits rightBits) y)
  else s.compare t.cmp x y
  (if t.takeTrue then "(" else "!(") ++ pred ++ ")"

def Syntax.expression? (s : Syntax) (plan : Plan p) (bounds : StoredWord.Bounds) : Term → Option String
  | .read span => some (s.read span.layout span.view (s.index span (some "lane")))
  | .fromInt32 p signed x => some (s.fromInt32 p signed (s.value plan x))
  -- Auto-vectorization can move the cast before a select that
  -- discards signaling NaNs. Only the explicit lane form is safe.
  | .truncInt32 .. => none
  | .truncWord p x => some (s.truncWord p (s.value plan x))
  | .scalar op => some (s.scalar (Id.run (op.traverse (pure ∘ s.value plan) (pure ∘ s.value plan))))
  | .extent v => some (s.extent v)
  | .imageRead .. => none
  | .gather view layout index => some (s.read layout view (s.value plan index))
  | .zeros side x => some (s.zeros side (plan.wordCap x < UInt32.size) (s.value plan x))
  | .magnitude x =>
    let word := s.value plan x
    let neg := s.binary .sub (s.word (.lit 0)) word
    some (s.choose (s.compare .le word neg) word neg)
  | .binary op x y => some (s.binary op (s.value plan x) (s.value plan y))
  | .select t a b =>
    let absolute := if t.isMinimum a b then do
      let (width,x) ← plan.carrierMagnitude? a b <|> plan.carrierMagnitude? b a
      s.magnitude? width (s.value plan x)
    else none
    if let some value := absolute then some value
    else if let some taken := plan.decideTest? t then some (s.value plan (if taken then a else b))
    else some (s.choose (s.test plan bounds t) (s.value plan a) (s.value plan b))

end Vive.Core.Loops.Lanes
