-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.RecordShapes
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Frame.TypeNames
import Vive.Surface.Syntax.Tree
import Vive.Surface.IntegerOp
import Vive.Core.WordLiteral
import Vive.IEEE.Bits

/-! Select operand domains and conversions from the visible scalar types. -/
namespace Vive.Surface.Frame

def RecordShapes.isWord (shapes : RecordShapes) (ty : String) : Bool :=
  shapes.scalar? ty matches some .word

def RecordShapes.integerDomain? (shapes : RecordShapes) (ty : String) : Option Core.IntDomain :=
  (shapes.scalar? ty).bind Core.Ty.intDomain?

/-- Resolve the scalar carrier before interpreting the spelling as a bit
    projection. A record can itself have a field named `bits`. -/
def RecordShapes.bitType? (shapes : RecordShapes) (name : String) : Option Core.Ty := do
  let ty ← shapes.scalar? name
  match ty with
  | .word | .fp _ | .octet | .integer _ | .var _ => some ty
  | _ => none

def RecordShapes.isInteger (shapes : RecordShapes) (ty : String) (wordAllowed := true) :=
  match shapes.scalar? ty with
  | some .word => wordAllowed
  | some (.integer _) | some .octet => true
  | some (.var n) => shapes.integerParam n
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

/-- An integer parameter can be instantiated with a nominal domain. -/
def RecordShapes.needsConstructor (shapes : RecordShapes) (ty : String) :=
  match shapes.scalar? ty with
  | some (.var n) => shapes.integerParam n
  | some t => nominalInteger t
  | none => false

@[inline] private def scalarFit (a b : Core.Ty) (explicit : Bool) : IntegerFit := Id.run do
  if a == b then return .identity
  if !explicit && (nominalInteger a || nominalInteger b) then return .checked
  let some dst := b.intDomain? | return .checked
  let some src := a.intDomain? |
    return if a == .boolean && dst.contains 0 && dst.contains 1 then .wider dst else .checked
  if b matches .integer (.interval ..) then return .checked
  if dst.lo ≤ src.lo ∧ src.hi ≤ dst.hi then
    if explicit || (src.rep.signed == dst.rep.signed && src.rep.bits ≤ dst.rep.bits && src != dst) then
      return .wider dst
  return .checked

@[inline] def RecordShapes.integerFit (shapes : RecordShapes) (source target : Option String)
    (explicit := false) :
    IntegerFit := Id.run do
  let some u := source | return .checked
  let some v := target | return .checked
  if u == v then return .identity
  let some a := shapes.scalar? u | return .checked
  let some b := shapes.scalar? v | return .checked
  return scalarFit a b explicit

def RecordShapes.widening? (shapes : RecordShapes) (source target : String) :=
  (shapes.integerFit (some source) (some target)).promotion?

/-- A scalar receiver reads a shared integer or Boolean through its
    declared element type. Reference receivers keep the original loan. -/
private def RecordShapes.integerReferent? (shapes : RecordShapes) (ty : Core.Ty) : Option String := do
  let .ref elem := ty | none
  if let .var n := elem then guard (shapes.integerParam n)
  else guard ((elem matches .boolean) || elem.intDomain?.isSome)
  return elem.spelling

structure IntegerRead where
  fit : IntegerFit
  referent? : Option String := none

def RecordShapes.integerRead (shapes : RecordShapes) (resolve : String → Option Core.Ty)
    (source target : Option String) (explicit := false) : IntegerRead := Id.run do
  let fit := shapes.integerFit source target explicit
  if fit matches .checked then
    if let some ty := (source.bind resolve).bind shapes.integerReferent? then
      return ⟨shapes.integerFit (some ty) target explicit, some ty⟩
  return {fit}

/-- A matching scalar already occupies the right place. An explicit
    conversion is needed when the source domain exceeds the receiver. -/
def IntegerRead.implicit (r : IntegerRead) : Bool :=
  match r.fit with
  | .identity => r.referent?.isSome
  | .wider _ => true
  | .checked => false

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
  return (shapes.widening? ty "word").isSome && (shapes.integerDomain? ty).any (·.contains n)

def RecordShapes.floatPrecision? (shapes : RecordShapes) (ty : String) : Option IEEE.Precision :=
  match shapes.scalar? ty with
  | some (.fp p) => some p
  | _ => none

@[inline] private def RecordShapes.floatSpelling? (shapes : RecordShapes) : Core.Ty → Option String
  | .fp p => some p.spelling
  | .var n => if shapes.floatParam n then some n else none
  | _ => none

def RecordShapes.floatName? (shapes : RecordShapes) (ty : String) : Option String :=
  (shapes.scalar? ty).bind shapes.floatSpelling?

inductive CastInput where
  | integer (read : IntegerRead)
  | floating (ty : String)

/-- Resolve an explicit cast once. Only a non-scalar can be a reference. -/
def RecordShapes.castInput (shapes : RecordShapes) (resolve : String → Option Core.Ty)
    (source target : Option String) : CastInput := Id.run do
  let some a := source.bind shapes.scalar? | return .integer (shapes.integerRead resolve source target true)
  if let some ty := shapes.floatSpelling? a then return .floating ty
  let some b := target.bind shapes.scalar? | return .integer {fit := .checked}
  return .integer {fit := scalarFit a b true}

/-- Evaluate closed expressions in each precision of the receiving type. -/
def RecordShapes.floatPrecisions? (shapes : RecordShapes) (ty : String) : Option (List IEEE.Precision) :=
  match shapes.scalar? ty with
  | some (.fp p) => some [p]
  | some (.var n) => if shapes.floatParam n then some Core.floatPrecisions else none
  | _ => none

/-- In call position, a declared procedure takes priority over a numeric type. -/
def RecordShapes.numericConstructor? {m} [Monad m] (shapes : RecordShapes)
    (types : TypeNames) (bound : String → m Bool) (target : String) : m (Option String) := do
  let name := types.annotation target
  let ty := match shapes.scalar? name with
    | some (.integer _) | some .octet => some name
    | some (.var n) => some (if shapes.integerParam n then name else n)
    | some (.fp p) => some p.spelling
    | some .word => some "word"
    | _ => none
  if ty.isSome && (← bound target) then return none
  return ty

/-- Ambient integer leaves take a full word containing a canonical signed
    or unsigned input. Small representations fit their 32-bit leaf. -/
def floatIntegerLeaf (rep : Core.IntRep) :=
  let promoted := if rep.bits < 32 then {rep with width := .u32} else rep
  "from_" ++ promoted.spelling

/-- Align the significand of a binary32 or binary64 encoding. Every
    exponent above bias + 63, including the special exponent, refuses.
    The hidden one occupies bit 63. A shift of at least 64 gives zero. -/
def RecordShapes.significand {m : Type → Type} [Monad m] (shapes : RecordShapes)
    (ty x : String) (word : String → List String → m String)
    (le : String → String → m Unit) : m (String × String × String × String) := do
  let (sign,mask,frac,pad,last) ← if let some p := shapes.floatPrecision? ty then
      let top := 2 ^ (p.width - 1)
      pure (toString top, toString (top - 1), toString p.fractionBits,
        toString (63 - p.fractionBits), toString (p.bias + 63))
    else do
      let sign ← word "type.msb_mask" [ty]
      let mask ← word "sub" [sign,"1"]
      let frac ← word "type.fraction_bits" [ty]
      let pad ← word "sub" ["63",frac]
      let last ← word "add" [← word "type.exponent_bias" [ty],"63"]
      pure (sign,mask,frac,pad,last)
  let raw ← word "fp.bits" [x]
  let magnitude ← word "and" [raw,mask]
  let exponent ← word "shr" [magnitude,frac]
  le exponent last
  let shift ← word "sub" [last,exponent]
  let aligned ← word "or" [← word "shl" [magnitude,pad],toString (2 ^ 63 : Nat)]
  return (raw,sign,aligned,shift)

/-- A decimal defaults to f64. A typed peer can supply f32 or a
    floating parameter. Core checks that the materialized pair agrees. -/
def RecordShapes.floatPair? (shapes : RecordShapes) (left right : String) : Option String :=
  let a := shapes.floatName? left
  if a.isNone || a == some "f64" then shapes.floatName? right <|> a else a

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
  ["+", "-", "*", "/", "%", "+%", "-%", "*%", "&", "|", "^", "min", "max"].contains op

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

/-- A typed operand fixes the arithmetic width of its subtree. Counts
    constrain only the shift distance, even when the data is a literal. -/
def contextualInteger : Expr → Bool
  | .literal .. => true
  | .unary op x => (op.text == "~" || op.text == "-") && contextualInteger x
  | .binary op x y =>
    contextualInteger x && ((IntegerOp.shift? op.text).isSome || (commonArithmetic op.text && contextualInteger y))
  | .call {text := "if word", ..} ⟨[_,a,b]⟩ => contextualInteger a && contextualInteger b
  | .propagate _ arg => contextualInteger arg
  | _ => false

private def untyped : Expr → Bool
  | .boolean .. => true
  | e => contextualInteger e

def RecordShapes.operandType (shapes : RecordShapes) (lhs rhs : Expr)
    (left right : String) (widen := true) : String := Id.run do
  if left == "word" && right == "word" then return "word"
  let b := untyped rhs
  -- A literal on the right needs no second traversal of a typed prefix.
  if b && shapes.fixedInteger left then return left
  let a := untyped lhs
  if widen && !a && !b then
    let x := if left == "bool" then "word" else left
    let y := if right == "bool" then "word" else right
    if (shapes.widening? y x).isSome then return x
    if (shapes.widening? x y).isSome then return y
  if !a && shapes.fixedInteger left then return left
  if (!b || a) && shapes.fixedInteger right then return right
  return (shapes.floatPair? left right).getD "word"

def RecordShapes.signedInteger (shapes : RecordShapes) (ty : String) :=
  (shapes.integerDomain? ty).any (·.rep.signed)

/-- Translate a concrete selector and its labels by the same offset.
    Signed neighbors around zero then form an ordinary unsigned interval.
    A type parameter uses typed equality until its domain is known. -/
inductive MatchKey where
  | word
  | boolean
  | encoded (ty : String) (domain : Core.IntDomain) (bias : UInt64)
  | generic (ty : String)
  deriving Inhabited

def RecordShapes.matchKey (shapes : RecordShapes) (ty : String) (resolve : String → Option Core.Ty) :
    MatchKey := Id.run do
  let scalar := fun t => (shapes.scalar? t).map (t, ·)
  let some (ty,t) := scalar ty <|> ((resolve ty).bind shapes.integerReferent?).bind scalar | return .word
  return match t with
  | .boolean => .boolean
  | .integer i =>
    if i.name?.isSome || i.storage.rep.signed then
      .encoded ty i.storage i.storage.rep.lower.natAbs.toUInt64
    else .word
  | .var n => if shapes.integerParam n then .generic ty else .word
  | _ => .word

def MatchKey.captureType : MatchKey → String
  | .generic ty => ty
  | _ => "word"

def MatchKey.literal? (key : MatchKey) (e : Expr) : Except String (Option Nat) := do
  let .encoded _ d bias := key | return none
  let n : Int ← match e with
    | .literal _ n => pure (Int.ofNat n)
    | .unary {text := "-", ..} (.literal _ n) => pure (-Int.ofNat n)
    | _ => return none
  unless d.contains n do throw s!"match key {n} is outside {d.lo}..={d.hi}"
  return some (Core.intWord n + bias).toNat

def RecordShapes.canBeNegative (shapes : RecordShapes) (ty : String) :=
  (shapes.scalar? ty).any fun t => (t matches .var _) || t.intDomain?.any (·.lo < 0)

/-- A pair of unsigned literal bounds can compare a single encoded
    subject. Dynamic bounds preserve distinct types and operand widths. -/
def RecordShapes.intervalPeer? (shapes : RecordShapes) (args : Array Expr) (types : Array String) : Option String :=
  if (args[1]! matches .literal ..) && (args[2]! matches .literal ..) && !shapes.canBeNegative types[0]! then none
  else
    let expression := args.any fun e => !integerAtom e && contextualInteger e
    types.find? fun ty => shapes.fixedInteger ty && (expression || (shapes.widening? ty "word").isNone)

def intervalType (peer? : Option String) (e : Expr) (ty : String) : String :=
  match peer? with
  | none => "word"
  | some peer => if untyped e then peer else ty

/-- The receiver supplies precision to decimal literals. Integer
    selections keep the common operand width unless both arms are untyped. -/
def RecordShapes.selectionType? (shapes : RecordShapes) (a b : Expr)
    (x y : String) (context : Option String := none) : Option String := do
  if let some ty := context.bind shapes.floatName? <|> shapes.floatPair? x y then return ty
  if let some ty := context.filter shapes.fixedInteger then
    if contextualInteger a && contextualInteger b then return ty
  (some (shapes.operandType a b x y)).filter shapes.fixedInteger

/-- Select a typed operation from the data operands, then the context.
    A fixed-width count can require conversion even for word data. -/
def RecordShapes.fixedOperation? (shapes : RecordShapes) (op : String)
    (left right target : Option String) : Option String :=
  if (IntegerOp.shift? op).isSome then
    let data := left <|> target
    if right.any shapes.fixedInteger then some (data.getD "word")
    else data.filter shapes.fixedInteger
  else (left <|> right <|> target).filter shapes.fixedInteger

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
