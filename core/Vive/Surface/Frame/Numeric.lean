-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.RecordShapes
import Vive.Surface.Syntax.Tree
import Vive.Surface.IntegerOp
import Vive.Core.WordLiteral

/-! Select operand domains and conversions from the visible scalar types. -/
namespace Vive.Surface.Frame

def RecordShapes.isWord (shapes : RecordShapes) (ty : String) : Bool :=
  shapes.scalar? ty matches some .word

def RecordShapes.integerDomain? (shapes : RecordShapes) (ty : String) : Option Core.IntDomain :=
  (shapes.scalar? ty).bind Core.Ty.intDomain?

/-- Resolve the scalar carrier before interpreting the spelling as a bit
    projection. A record can itself have a field named `bits`. -/
def RecordShapes.bitType? (shapes : RecordShapes) (name : String) (floatParam : Option String := none) : Option Core.Ty := do
  if floatParam == some name then return .var name
  let ty ← shapes.scalar? name
  match ty with
  | .word | .fp _ | .octet | .integer _ => some ty
  | _ => none

def RecordShapes.isInteger (shapes : RecordShapes) (ty : String) (wordAllowed := true) :=
  match shapes.scalar? ty with
  | some .word => wordAllowed
  | some (.integer _) | some .octet => true
  | _ => false

def RecordShapes.fixedInteger (shapes : RecordShapes) (ty : String) :=
  shapes.isInteger ty false

def RecordShapes.boolean (shapes : RecordShapes) (ty : String) :=
  shapes.scalar? ty matches some .boolean

/-- The same integer moves unchanged. A wider type preserves every
    value. Every other conversion needs a check. -/
inductive IntegerFit where
  | identity
  | wider (target : Core.IntDomain)
  | checked

def IntegerFit.promotion? : IntegerFit → Option Core.IntDomain
  | .wider d => some d
  | _ => none

private def nominalInteger : Core.Ty → Bool
  | .integer i => i.name?.isSome
  | _ => false

@[inline] def RecordShapes.integerFit (shapes : RecordShapes) (source target : Option String) :
    IntegerFit := Id.run do
  let some u := source | return .checked
  let some v := target | return .checked
  if u == v then return .identity
  let some a := shapes.scalar? u | return .checked
  let some b := shapes.scalar? v | return .checked
  if a == b then return .identity
  if nominalInteger a || nominalInteger b then return .checked
  let some src := a.intDomain? | return .checked
  let some dst := b.intDomain? | return .checked
  if dst.lo ≤ src.lo ∧ src.hi ≤ dst.hi then return .wider dst
  return .checked

def RecordShapes.widening? (shapes : RecordShapes) (source target : String) :=
  (shapes.integerFit (some source) (some target)).promotion?

/-- A scalar receiver reads a shared integer reference through its
    declared element type. Reference receivers keep the original loan. -/
private def integerReferent? (ty : Core.Ty) : Option String := do
  let .ref elem := ty | none
  guard elem.intDomain?.isSome
  return elem.spelling

structure IntegerRead where
  fit : IntegerFit
  referent? : Option String := none

def RecordShapes.integerRead (shapes : RecordShapes) (resolve : String → Option Core.Ty)
    (source target : Option String) : IntegerRead := Id.run do
  let fit := shapes.integerFit source target
  if fit matches .checked then
    if let some ty := (source.bind resolve).bind integerReferent? then
      return ⟨shapes.integerFit (some ty) target, some ty⟩
  return {fit}

/-- A matching scalar already occupies the right place. An explicit
    conversion is needed when the source domain exceeds the receiver. -/
def IntegerRead.implicit (r : IntegerRead) : Bool :=
  match r.fit with
  | .identity => r.referent?.isSome
  | .wider _ => true
  | .checked => false

def RecordShapes.convertsToWord (shapes : RecordShapes) (resolve : String → Option Core.Ty) (ty : String) :=
  shapes.fixedInteger ty || ((resolve ty).bind integerReferent?).isSome

/-- A destination for an explicit word conversion must admit the
    unsigned word domain. Otherwise using it could erase the sign check. -/
def RecordShapes.narrowsWord (shapes : RecordShapes) (ty : String) :=
  shapes.fixedInteger ty && (shapes.integerFit (some "word") (some ty) matches .checked)

/-- For a comparison against an in-domain literal, a total word promotion
    lets the test branch directly. Preserve contextual typing elsewhere. -/
def RecordShapes.wordTest {m : Type → Type} [Monad m] (shapes : RecordShapes)
    (typeFor : Expr → m String) (e other : Expr) : m Bool := do
  let .literal _ n := other | return false
  unless e matches .name .. | .field .. | .index .. do return false
  let ty ← typeFor e
  return ty != "word" && (shapes.integerDomain? ty).any (fun d => d.lo ≥ 0 && d.contains n)

def wordConstructor (name : String) := name == "Word" || name == "word"

def RecordShapes.floatPrecision? (shapes : RecordShapes) (ty : String) : Option IEEE.Precision :=
  match shapes.scalar? ty with
  | some (.fp p) => some p
  | _ => none

def RecordShapes.floatName? (shapes : RecordShapes) (ty : String) : Option String :=
  (shapes.floatPrecision? ty).map (·.spelling)

/-- In call position, a declared procedure takes priority over a numeric type. -/
def RecordShapes.numericConstructor? {m} [Monad m] (shapes : RecordShapes)
    (bound : String → m Bool) (name : String) : m (Option String) := do
  let ty := if shapes.fixedInteger name then some name
    else shapes.floatName? name <|> if wordConstructor name then some "word" else none
  if ty.isSome && (← bound name) then return none
  return ty

/-- Ambient integer leaves take a full word containing a canonical signed
    or unsigned input. Small representations fit their 32-bit leaf. -/
def floatIntegerLeaf (rep : Core.IntRep) :=
  let promoted := if rep.bits < 32 then {rep with width := .u32} else rep
  "from_" ++ promoted.spelling

def extremum (name : String) := name == "min" || name == "max"

/-- A decimal operand defaults to f64. A binary32 peer supplies a
    narrower precision. Core checks that the materialized pair agrees. -/
def RecordShapes.floatPair? (shapes : RecordShapes) (left right : String) : Option String :=
  let b := shapes.floatName? right
  if b == some "f32" then b else shapes.floatName? left <|> b

/-- At most one operand needs promotion. Literal operands have no
    storage type and keep their existing contextual interpretation. -/
@[inline] def RecordShapes.integerOperands {m : Type → Type} [Monad m] (shapes : RecordShapes)
    (x y : String) (left right : Option String) (cast : String → String → Core.IntDomain → m String) :
    m (String × String) := do
  let some a := left | return (x,y)
  let some b := right | return (x,y)
  if let some d := shapes.widening? a b then return (← cast x b d,y)
  if let some d := shapes.widening? b a then return (x,← cast y a d)
  return (x,y)

/-- A shift count has its own domain. Other integer operators
    compute in the domain of one of their operands. -/
def commonArithmetic (op : String) :=
  ["+", "-", "*", "/", "%", "+%", "-%", "*%", "&", "|", "^"].contains op

/-- Only a source literal itself receives the precision of a float context.
    Arithmetic on integer operands stays in its original domain. -/
def decimalAtom? : Expr → Option Token
  | .name t | .literal t _
  | .unary { text := "-", .. } (.name t) | .unary { text := "-", .. } (.literal t _) =>
    if t.isBase10 then some t else none
  | _ => none

/-- A bare integer literal takes its domain from the other operand or the
    destination. Only a negative value needs a signed default. -/
def negatedInteger? : Expr → Option Nat
  | .unary {text := "-", ..} (.literal _ n) => some n
  | _ => none

def integerAtom (e : Expr) := (e matches .literal ..) || (negatedInteger? e).isSome
def negativeAtom (e : Expr) := (negatedInteger? e).any (· != 0)

/-- Two integer literals need a signed domain if either is negative. -/
def signedLiterals (a b : Expr) :=
  (negativeAtom a && integerAtom b) || (negativeAtom b && integerAtom a)

def numericAtom (e : Expr) := integerAtom e || (decimalAtom? e).isSome

private def untyped : Expr → Bool
  | .literal .. | .boolean .. | .unary _ (.literal ..) => true
  | _ => false

def RecordShapes.operandType (shapes : RecordShapes) (lhs rhs : Expr)
    (left right : String) (widen := true) : String := Id.run do
  let known (e : Expr) (ty : String) :=
    if untyped e then none else some (if ty == "bool" then "word" else ty)
  -- Preserve the left domain when two representations have equal bounds.
  let (b,a) ← if widen then
      shapes.integerOperands right left (known rhs right) (known lhs left) fun _ ty _ => pure ty
    else pure (right,left)
  -- A typed peer takes precedence over a literal's inferred width.
  if shapes.fixedInteger a && (!integerAtom lhs || integerAtom rhs) then return a
  if !widen && !integerAtom lhs && shapes.isWord a then return a
  if shapes.fixedInteger b && (!integerAtom rhs || integerAtom lhs) then return b
  return (shapes.floatPair? a b).getD "word"

def RecordShapes.signedInteger (shapes : RecordShapes) (ty : String) :=
  (shapes.integerDomain? ty).any (·.rep.signed)

def RecordShapes.canBeNegative (shapes : RecordShapes) (ty : String) :=
  (shapes.integerDomain? ty).any (fun d => d.lo < 0)

/-- Intervals over nonnegative domains share the word representation.
    In a signed interval, literals get the signed context and typed
    operands keep their storage type for the two pairwise promotions. -/
def intervalType (peer? : Option String) (e : Expr) (ty : String) : String :=
  match peer? with
  | none => "word"
  | some peer => if untyped e then peer else ty

/-- A conditional or extremum keeps word promotion when both inputs fit.
    Selecting floats needs ambient arithmetic only for an extremum. -/
def RecordShapes.selectionType? (shapes : RecordShapes) (floating : Bool) (a b : Expr)
    (x y : String) : Option String := do
  if floating then
    if let some ty := shapes.floatPair? x y then return ty
  let ty := shapes.operandType a b x y
  guard (shapes.canBeNegative ty)
  return ty

/-- Test the evaluated operand before word promotion erases its domain. -/
def RecordShapes.extremumFits (shapes : RecordShapes) (target value : String) (source : Option String) : Bool :=
  if let some n := value.toNat? then (shapes.integerDomain? target).any (·.contains n)
  else !(source.any shapes.canBeNegative || shapes.integerFit source (some target) matches .checked)

/-- Select the typed Core operation when either operand is fixed-width.
    A typed shift count never changes the representation of word data. -/
def RecordShapes.fixedOperation? (shapes : RecordShapes) (op : String)
    (left right : Option String) : Option String :=
  if left.any shapes.fixedInteger then left
  else if right.any shapes.fixedInteger then
    if (IntegerOp.shift? op).isSome && left.any shapes.isWord then left else right
  else none

/-- Counts at or above the width have the same checked refusal.
    Masked shifts observe only the residue. -/
def literalShiftCount (r : Core.IntRep) (checked : Bool) (n : Nat) : Nat :=
  if checked then min n r.bits else n % r.bits

/-- Core integer slots agree on a single type. A checked count may
    narrow only by a checked conversion. A masked count needs just
    the low bits. For refined data, shift in the underlying type and
    check the result before committing to the original destination. -/
def RecordShapes.shift {m : Type → Type} [Monad m] (shapes : RecordShapes)
    (checked : Bool) (ty : String) (left right : Option String) (dst x y : String)
    (slot : String → m String) (convert : Option Core.IntDomain → String → String → m Unit)
    (compute : String → String → String → m Unit) : m Unit := do
  if shapes.integerFit right (some ty) matches .identity then return ← compute dst x y
  let some data := shapes.scalar? ty | return ← compute dst x y
  let some dom := data.intDomain? | return ← compute dst x y
  let some count := right | do
    let .ok (some k) := Core.wordLiteral? y | return ← compute dst x y
    let operand := if k.toNat ≤ dom.rep.upper.toNat then y else toString (literalShiftCount dom.rep checked k.toNat)
    compute dst x operand
  let refined := checked && !dom.unrestricted && !nominalInteger data
  let carrier := if refined then dom.rep.spelling else ty
  let full := Core.IntDomain.full dom.rep
  let k ← slot carrier
  convert (if checked then shapes.widening? count carrier else some full) k y
  if !refined then return ← compute dst x k
  let v ← slot carrier
  if left.isSome then
    convert (some full) v x
    compute v v k
  else compute v x k
  convert none dst v

end Vive.Surface.Frame
