-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Integer
import Vive.Surface.Frame.RecordShapes
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Frame.TypeNames
import Vive.Surface.Syntax.Tree
import Vive.Surface.IntegerOp
import Vive.Core.WordLiteral
import Vive.IEEE.Bits
import Vive.Source.Float

/-! Select operand domains and conversions from the visible scalar types. -/
namespace Vive.Surface.Frame

def RecordShapes.isWord (shapes : RecordShapes) (ty : String) : Bool :=
  shapes.scalar? ty matches some .word

def RecordShapes.integerDomain? (shapes : RecordShapes) (ty : String) : Option Core.IntDomain :=
  (shapes.scalar? ty).bind Core.Ty.intDomain?

def booleanEncodingError := "Convert bool to word before reading its numeric encoding."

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

@[inline] def scalarFit (a b : Core.Ty) (explicit : Bool) : IntegerFit := Id.run do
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

/-- Boolean promotion must preserve both values, even for a literal.
    A generic integer parameter may instantiate to a nominal domain. -/
def RecordShapes.booleanNeedsConstructor (shapes : RecordShapes) (ty : String) : Bool :=
  match shapes.scalar? ty with
  | some (.var n) => shapes.integerParam n
  | some t@(.integer ..) => (scalarFit .boolean t false).promotion?.isNone
  | _ => false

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

/-- Numeric operators read a shared scalar at the referent's own
    width. Other uses of its name can still select the descriptor. -/
private def RecordShapes.sharedScalar? (shapes : RecordShapes) (ty : Core.Ty) : Option Core.Ty := do
  let .ref elem := ty | none
  if let .var n := elem then guard (shapes.scalarParam n)
  else guard elem.isScalar
  return elem

def RecordShapes.scalarReferent? (shapes : RecordShapes) (ty : Core.Ty) :=
  (shapes.sharedScalar? ty).map shapes.captured.spelling

def RecordShapes.scalarOperand? (shapes : RecordShapes) (resolve : String → Option Core.Ty) (ty : String) :=
  shapes.scalar? ty <|> (resolve ty).bind shapes.sharedScalar?

/-- A Boolean alias and a shared Boolean have the same numeric role
    as a direct Boolean. Keep every integer's declared identity. -/
@[inline] def RecordShapes.resolvedNumberType (shapes : RecordShapes) (resolve : String → Option Core.Ty)
    (ty : String) : Option Core.Ty → String
  | some .boolean => "bool"
  | some _ => ty
  | none => ((resolve ty).bind shapes.scalarReferent?).getD ty

def RecordShapes.numberType (shapes : RecordShapes) (resolve : String → Option Core.Ty) (ty : String) :=
  if ty == "word" then ty else shapes.resolvedNumberType resolve ty (shapes.scalar? ty)

/-- A Boolean used as shift data or in unary arithmetic supplies a word. -/
def arithmeticType (ty : String) := if ty == "bool" then "word" else ty

structure IntegerRead where
  fit : IntegerFit
  referent? : Option String := none

def RecordShapes.integerRead (shapes : RecordShapes) (resolve : String → Option Core.Ty)
    (source target : Option String) (explicit := false) : IntegerRead := Id.run do
  let fit := shapes.integerFit source target explicit
  if fit matches .checked then
    if let some ty := (source.bind resolve).bind shapes.scalarReferent? then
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

/-- A layout word or literal encoding is already a complete word.
    Use its digits when the receiving operand is also a word. -/
def wordConstant? : Expr → Option Nat
  | .call {role := .integer "word", ..} ⟨[.literal _ n]⟩
  | .field (.literal _ n) {text := "bits", ..} =>
    if n ≤ Core.IntDomain.word.hi then some n else none
  | _ => none

/-- A word subject keeps its domain when either limit is a layout
    word. Other subjects retain the ordinary literal interval rule. -/
def constantBounds? {m : Type → Type} [Monad m] (low high : Expr) (subject : m String) :
    m (Option (Nat × Nat)) := do
  if let (.literal _ lo,.literal _ hi) := (low,high) then return some (lo,hi)
  let bound := fun e => match e with | .literal _ n => some n | _ => wordConstant? e
  let some lo := bound low | return none
  let some hi := bound high | return none
  return if (← subject) == "word" then some (lo,hi) else none

/-- A primitive constant can stay immediate if its peer already fixes
    the common width. Resolve both names in the reader's lexical scope. -/
@[inline] def RecordShapes.immediate? {m : Type → Type} [Monad m] (shapes : RecordShapes)
    (constructor : Token → m (Option String)) (peerType : String → m (Option String))
    (e other : Expr) : m (Option Nat) := do
  let (.call t ⟨[.literal _ n]⟩, .name peer) := (e, other) | return none
  let some rep := StaticWord.integer? t.text | return none
  unless n ≤ (Core.IntDomain.full rep).hi do return none
  let known := match t.role with | .integer ty => ty == t.text | _ => false
  unless known do
    unless (← constructor t) == some t.text do return none
  let some ty ← peerType peer.text | return none
  return if t.text == ty || (shapes.widening? t.text ty).isSome then some n else none

/-- For a comparison against an in-domain literal, a total word promotion
    lets the test branch directly. Preserve contextual typing elsewhere. -/
def RecordShapes.wordTest {m : Type → Type} [Monad m] (shapes : RecordShapes)
    (typeFor : Expr → m String) (e other : Expr) : m Bool := do
  let .literal _ n := other.constantDigits | return false
  unless e matches .name .. | .field .. | .index .. do return false
  let ty ← typeFor e
  if let .call t _ := other then
    unless t.text == ty do return false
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

def integerAtom? : Expr → Option Int
  | .literal _ n => some n
  | e => (negatedInteger? e).map fun n => -(n : Int)

def integerAtom (e : Expr) := (e matches .literal ..) || (negatedInteger? e).isSome
def immediateNumber (e : Expr) := integerAtom e || (e matches .boolean ..)
def negativeAtom (e : Expr) := (negatedInteger? e).any (· != 0)

/-- A negative integer literal is exact, even in a wrapping expression. -/
def RecordShapes.negativeType? (shapes : RecordShapes) (n : Nat)
    (context : Option String) : Except String (Option String) := do
  let some ty := context | return if n == 0 then none else some "i64"
  if shapes.fixedInteger ty then return some ty
  if n != 0 && shapes.isWord ty then
    throw s!"literal -{n} is outside word. To negate a word, write -word({n})."
  return none

/-- Two integer literals need a signed domain if either is negative. -/
def signedLiterals (a b : Expr) :=
  (negativeAtom a && integerAtom b) || (negativeAtom b && integerAtom a)

/-- The default signedness of integer literal expressions. A typed data
    operand fixes its own width. Neither a shift count nor a condition
    constrains the type of the value. -/
def literalSign? : Expr → Option Bool
  | .literal .. => some false
  | e@(.unary op x) =>
    if negativeAtom e then some true
    else if op.text == "~" || op.text == "-" then literalSign? x else none
  | .binary op x y => do
    let a ← literalSign? x
    if (IntegerOp.shift? op.text).isSome then return a
    guard (commonArithmetic op.text)
    let b ← literalSign? y
    return a || b
  | .call {text := "if word", ..} ⟨[_,x,y]⟩ => do
    let a ← literalSign? x
    let b ← literalSign? y
    return a || b
  | .propagate _ arg => literalSign? arg
  | _ => none

def contextualInteger (e : Expr) := (literalSign? e).isSome

/-- A decimal expression without a typed operand can take a peer's precision. -/
def contextualFloat : Expr → Bool
  | .name t => t.isDecimal
  | .call {text := "if word", ..} ⟨[_,a,b]⟩ =>
    ((decimalAtom? a).isSome || contextualFloat a) && ((decimalAtom? b).isSome || contextualFloat b)
  | .call t ⟨args⟩ => t.intrinsic "static" || t.floatIntrinsic?.isSome &&
      args.attach.all (fun arg => (decimalAtom? arg.val).isSome || contextualFloat arg.val)
  | .unary _ e => contextualFloat e
  | .binary op a b =>
    if (extremum op.text && (decimalAtom? a).isSome) || contextualFloat a then
      (decimalAtom? b).isSome || contextualFloat b
    else (decimalAtom? a).isSome && contextualFloat b
  | _ => false
decreasing_by
  all_goals first | decreasing_tactic | have := List.sizeOf_lt_of_mem arg.property; simp_wf; omega

private def untyped : Expr → Bool
  | .boolean .. => true
  | e => contextualInteger e

def RecordShapes.operandType (shapes : RecordShapes) (lhs rhs : Expr)
    (left right : String) (widen := true) : String := Id.run do
  if left == "word" && right == "word" then return "word"
  let b := untyped rhs || right == "bool"
  -- A literal on the right needs no second traversal of a typed prefix.
  if b && shapes.fixedInteger left then return left
  let a := untyped lhs || left == "bool"
  if widen && !a && !b then
    if (shapes.widening? right left).isSome then return left
    if (shapes.widening? left right).isSome then return right
    -- A typed word cannot inherit a narrower width from the other arm.
    if (left == "word" && shapes.fixedInteger right) ||
        (right == "word" && shapes.fixedInteger left) then return "word"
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
  let some (ty,t) := scalar ty <|> ((resolve ty).bind shapes.scalarReferent?).bind scalar | return .word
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
  let some n := integerAtom? e | return none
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
  | some peer => if ty == "bool" || untyped e then peer else ty

/-- The receiver supplies precision to decimal literals. Integer
    selections keep the common operand width unless both arms are untyped. -/
def RecordShapes.selectionType? (shapes : RecordShapes) (a b : Expr)
    (x y : String) (context : Option String := none) : Option String := do
  if let some ty := context.bind shapes.floatName? <|> shapes.floatPair? x y then return ty
  if let some ty := context.filter shapes.fixedInteger then
    if (contextualInteger a || x == "bool") && (contextualInteger b || y == "bool") then return ty
  (some (shapes.operandType a b x y)).filter shapes.fixedInteger

/-- Select a typed operation from the data operands, then the context.
    A typed count selects an integer shift even for word data. -/
def RecordShapes.fixedOperation? (shapes : RecordShapes) (op : String)
    (left right target : Option String) : Option String :=
  if (IntegerOp.shift? op).isSome then
    let data := left <|> target
    if right.any shapes.fixedInteger then some (data.getD "word")
    else data.filter shapes.fixedInteger
  else (left <|> right <|> target).filter shapes.fixedInteger

end Vive.Surface.Frame
