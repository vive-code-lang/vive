-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Body

namespace Vive.Core.Loops.Lanes

private def scaledTerm (scale divisor : Nat) (word : Arg → String) (coordinate : String) : String :=
  let q := if divisor == 1 then coordinate else s!"({coordinate} / {word (.lit divisor.toUInt64)})"
  if scale == 1 then q else s!"({q} * {word (.lit scale.toUInt64)})"

private def scaled (s : Span) := scaledTerm s.scale s.divisor

def Origin.expr (origin : Origin) (arg : Arg → String) (fitted := false) :=
  match origin with
  | .word c => scaledTerm c.scale c.divisor arg (arg (.reg c.axis))
  | .cell i k =>
    let x := arg (.reg i)
    let n := arg (.lit k)
    if fitted then s!"({x} * {n})" else s!"({x} > UINT64_MAX / {n} ? UINT64_MAX : {x} * {n})"
  | .extent view => s!"({arg (.reg view)}).len"

/-- A preflighted index in target word arithmetic. -/
def Span.indexExpr (s : Span) (word : Arg → String) (lane : Option String := none) : String :=
  let cursor := word (.reg s.cursor)
  let term := scaled s word (lane.elim cursor fun n => s!"({cursor} + {n})")
  let start := s.base.elim term fun t => s!"({t.expr word true} + {term})"
  if s.offset == 0 then start else s!"({start} + {word (.lit s.offset.toUInt64)})"

/-- Byte length of the envelope for a nonempty fitted group, from its
    first addressed byte to the byte just beyond its final element. -/
private def envelope (s : Span) (bytes : Nat) (word : Arg → String) (count : String) : String :=
  if s.divisor == 1 && s.scale == bytes then
    if s.scale == 1 then count else s!"({count} * {word (.lit s.scale.toUInt64)})"
  else
    let cursor := word (.reg s.cursor)
    let final := s!"({cursor} + ({count} - 1))"
    s!"({scaled s word final} - {scaled s word cursor} + {word (.lit bytes.toUInt64)})"

def Span.envelopeExpr (s : Span) := envelope s s.layout.bytes

def RecordWindow.envelopeExpr (w : RecordWindow) := envelope w.first w.width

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
  truncWord : IEEE.Precision → IEEE.Ambient.IntKind → Value → String → String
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
  else if plan.ranges.get.compare32 t then s.compare t.cmp (s.narrow 32 x) (s.narrow 32 y)
  else s.compare t.cmp x y
  (if t.takeTrue then "(" else "!(") ++ pred ++ ")"

def Syntax.expression? (s : Syntax) (plan : Plan p) (bounds : StoredWord.Bounds) : Term → Option String
  | .read span => some (s.read span.layout span.view (s.index span (some "lane")))
  | .fromInt32 p signed x => some (s.fromInt32 p signed (s.value plan x))
  -- Auto-vectorization can move the cast before a select that
  -- discards signaling NaNs. Only the explicit lane form is safe.
  | .trunc _ .i32 _ | .trunc _ .u32 _ => none
  | .trunc p k x => some (s.truncWord p k x (s.value plan x))
  | .scalar op => some (s.scalar (Id.run (op.traverse (pure ∘ s.value plan) (pure ∘ s.value plan))))
  | .extent v => some (s.extent v)
  | .imageRead .. => none
  | .gather view layout index => some (s.read layout view (s.value plan index))
  | .zeros side x => some (s.zeros side (plan.wordCap x < UInt32.size) (s.value plan x))
  | .magnitude x =>
    let word := s.value plan x
    let neg := s.binary .sub (s.word (.lit 0)) word
    let project := if plan.signed32 x then s.narrow 32 else id
    let word := project word
    let neg := project neg
    some (s.choose (s.compare .le word neg) word neg)
  | .binary op x y => some (s.binary op (s.value plan x) (s.value plan y))
  | .select t a b =>
    let absolute := do
      let (width,x) ← plan.body.carrierMagnitude? t a b
      guard (plan.wordCap x < 2^width)
      s.magnitude? width (s.value plan x)
    if let some value := absolute then some value
    else if let some taken := plan.decideTest? t then some (s.value plan (if taken then a else b))
    else some (s.choose (s.test plan bounds t) (s.value plan a) (s.value plan b))

end Vive.Core.Loops.Lanes
