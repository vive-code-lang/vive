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

@[inline] def RecordShapes.integerCarrier (shapes : RecordShapes) (t : Core.Ty) (wordAllowed := true) :=
  match t with
  | .word => wordAllowed
  | .integer _ | .octet => true
  | .var n => shapes.integerParam n
  | _ => false

def RecordShapes.isInteger (shapes : RecordShapes) (ty : String) (wordAllowed := true) :=
  (shapes.scalar? ty).any (shapes.integerCarrier · wordAllowed)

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

def scalarFit (a b : Core.Ty) (explicit : Bool) : IntegerFit := Id.run do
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
def RecordShapes.booleanNeedsConstructor (shapes : RecordShapes) (ty : Core.Ty) : Bool :=
  match ty with
  | .var n => shapes.integerParam n
  | t@(.integer ..) => (scalarFit .boolean t false).promotion?.isNone
  | _ => false

def RecordShapes.integerFit (shapes : RecordShapes) (source target : Option String)
    (explicit := false) :
    IntegerFit := Id.run do
  let some u := source | return .checked
  let some v := target | return .checked
  if u == v then return .identity
  let some a := shapes.scalar? u | return .checked
  let some b := shapes.scalar? v | return .checked
  return scalarFit a b explicit

/-- A receiving type must occur among the supplied integers and admit
    every one of them by an implicit conversion. -/
def RecordShapes.commonInteger? (shapes : RecordShapes) (types : Array String) : Option String :=
  -- A member that can receive every input survives the fold. Verify
  -- the candidate because earlier inputs can be incomparable.
  let candidate := types.foldl (fun prev ty =>
    if prev.isNone || (shapes.integerFit prev (some ty) matches .wider _) then some ty else prev) none
  candidate.filter fun dst => shapes.isInteger dst && types.all fun src =>
    !(shapes.integerFit (some src) (some dst) matches .checked)

def RecordShapes.widening? (shapes : RecordShapes) (source target : String) :=
  (shapes.integerFit (some source) (some target)).promotion?

/-- Resolve each operand once when either side may widen to match the other. -/
private def RecordShapes.widerOperand? (shapes : RecordShapes) (left right : String) : Option (String × Core.IntDomain) := do
  guard (left != right)
  let a ← shapes.scalar? left
  let b ← shapes.scalar? right
  if let .wider d := scalarFit a b false then return (right,d)
  return (left,← (scalarFit b a false).promotion?)

/-- The two-way choice prefers widening the left operand. -/
theorem RecordShapes.widerOperand_eq (s : RecordShapes) (left right : String) :
    s.widerOperand? left right =
      ((s.widening? left right).map (right,·) <|> (s.widening? right left).map (left,·)) := by
  by_cases same : left = right
  · subst right
    simp [guard,Id.run,widerOperand?,widening?,integerFit,IntegerFit.promotion?] <;> try rfl
  · have other := Ne.symm same
    cases l : s.scalar? left <;> cases r : s.scalar? right <;>
      simp [guard,Id.run,widerOperand?,widening?,integerFit,l,r,same,other,IntegerFit.promotion?] <;> try rfl
    rename_i a b
    cases scalarFit a b false <;> cases scalarFit b a false <;> rfl

/-- Numeric operators read a shared scalar at the referent's own
    width. Other uses of its name can still select the descriptor. -/
private def RecordShapes.sharedScalar? (shapes : RecordShapes) (ty : Core.Ty) : Option Core.Ty := do
  let .ref elem := ty | none
  (some elem).filter shapes.scalarCarrier

def RecordShapes.scalarReferent? (shapes : RecordShapes) (ty : Core.Ty) :=
  (shapes.sharedScalar? ty).map shapes.captured.spelling

def RecordShapes.scalarOperand? (shapes : RecordShapes) (resolve : String → Option Core.Ty) (ty : String) :=
  shapes.scalar? ty <|> (resolve ty).bind shapes.sharedScalar?

/-- Preserve the written referent. An alias may contain type
    arguments that determine a subsequent specialization. -/
def RecordShapes.scalarLoan? (shapes : RecordShapes) (ty : String) : Option String := do
  guard (if ty.back == '>' then !shapes.scalarSlots.contains ty else !shapes.isScalar ty)
  if let some s := shapes.lookup? (Text.before ty '<') then
    guard (s.layout matches .reference _ | .atom (.var _))
  let ("ref",[value]) ← (shapes.application (unanchored ty)).toOption | none
  guard (shapes.isScalar value)
  return value

/-- A Boolean alias and a shared Boolean have the same numeric role
    as a direct Boolean. Keep every integer's declared identity. -/
@[inline] def RecordShapes.resolvedNumberType (shapes : RecordShapes) (resolve : String → Option Core.Ty)
    (ty : String) : Option Core.Ty → String
  | some .boolean => "bool"
  | some _ => ty
  | none =>
    match shapes.scalarLoan? ty with
    | some value => if shapes.boolean value then "bool" else value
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
  let some src := source | return {fit := .checked}
  if source == target then return {fit := .identity}
  if let some a := shapes.scalar? src then
    let some b := target.bind shapes.scalar? | return {fit := .checked}
    return {fit := scalarFit a b explicit}
  let some ty := (resolve src).bind shapes.scalarReferent? | return {fit := .checked}
  return ⟨shapes.integerFit (some ty) target explicit, some ty⟩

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

def RecordShapes.canBeNegative (shapes : RecordShapes) (ty : String) :=
  (shapes.scalar? ty).any fun t => (t matches .var _) || t.intDomain?.any (·.lo < 0)

/-- A word subject keeps its domain when either limit is a layout
    word. Other subjects retain the ordinary literal interval rule. -/
def RecordShapes.constantBounds? {m : Type → Type} [Monad m] (shapes : RecordShapes)
    (low high : Expr) (subject : m String) : m (Option (Nat × Nat)) := do
  if let (.literal _ lo,.literal _ hi) := (low,high) then
    return if shapes.canBeNegative (← subject) then none else some (lo,hi)
  let bound := fun e => match e with | .literal _ n => some n | _ => wordConstant? e
  let some lo := bound low | return none
  let some hi := bound high | return none
  return if (← subject) == "word" then some (lo,hi) else none

/-- A named peer fixes the common width. An already materialized
    expression can carry a literal in its own domain as well. -/
@[inline] def RecordShapes.immediate? {m : Type → Type} [Monad m] (shapes : RecordShapes)
    (constructor : Token → m (Option String)) (peerType : String → m (Option String))
    (e other : Expr) (saved : Option (m (Option String))) : m (Option Nat) := do
  let .call t ⟨[.literal _ n]⟩ := e | return none
  let reader? := if let .name peer := other then some (peerType peer.text) else saved
  let some reader := reader? | return none
  let some rep := StaticWord.integer? t.text | return none
  unless n ≤ (Core.IntDomain.full rep).hi do return none
  let known := match t.role with | .integer ty => ty == t.text | _ => false
  unless known do
    unless (← constructor t) == some t.text do return none
  let some ty ← reader | return none
  return if t.text == ty || ((other matches .name ..) && (shapes.widening? t.text ty).isSome) then some n else none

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

@[inline] def RecordShapes.floatSpelling? (shapes : RecordShapes) : Core.Ty → Option String
  | .fp p => some p.spelling
  | .var n => if shapes.floatParam n then some n else none
  | _ => none

def RecordShapes.floatName? (shapes : RecordShapes) (ty : String) : Option String :=
  (shapes.scalar? ty).bind shapes.floatSpelling?

/-- Evaluate closed expressions in each precision of the receiving type. -/
def RecordShapes.floatPrecisions? (shapes : RecordShapes) (ty : String) : Option (List IEEE.Precision) :=
  match shapes.scalar? ty with
  | some (.fp p) => some [p]
  | some (.var n) => if shapes.floatParam n then some Core.floatPrecisions else none
  | _ => none

/-- In call position, a declared procedure takes priority over a numeric type. -/
def RecordShapes.numericConstructor? {m} [Monad m] (shapes : RecordShapes)
    (types : TypeNames) (bound : String → m Bool) (target : String) : m (Option String) := do
  if ← bound target then return none
  let name := types.annotation target
  return (shapes.bitType? name).map fun _ => name

/-- Ambient integer leaves take a full word containing a canonical signed
    or unsigned input. Small representations fit their 32-bit leaf. -/
def floatIntegerLeaf (rep : Core.IntRep) :=
  let promoted := if rep.bits < 32 then {rep with width := .u32} else rep
  "from_" ++ promoted.spelling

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
  let some (target,d) := shapes.widerOperand? a b | return (x,y)
  if target == b then return (← cast x b d,y)
  return (x,← cast y a d)

def arithmeticOperator (op : String) := extremum op || (IntegerOp.parse? op).isSome

/-- A shift count has its own domain. Other integer operators
    compute in the domain of one of their operands. -/
def commonArithmetic (op : String) := extremum op || (IntegerOp.parse? op).any (!·.shifts)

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
  if shapes.boolean ty then throw s!"expected bool, found integer literal -{n}. Use true or false."
  if n != 0 && shapes.isWord ty then
    throw s!"literal -{n} is outside word. To negate a word, write -word({n})."
  return none

/-- Two integer literals need a signed domain if either is negative. -/
def signedLiterals (a b : Expr) :=
  (negativeAtom a && integerAtom b) || (negativeAtom b && integerAtom a)

/-- The default signedness of integer literal expressions. A typed data
    operand fixes its own width. Neither a shift count nor a condition
    constrains the type of the value. -/
def literalSign? (e : Expr) := sign e false
where
  sign : Expr → Bool → Option Bool
    | .literal .., signed => some signed
    | e@(.unary op x), signed =>
      if negativeAtom e then some true
      else if op.text == "~" || op.text == "-" then sign x signed else none
    | .binary op x (.literal ..), signed =>
      if arithmeticOperator op.text then sign x signed else none
    | .binary op x y, signed =>
      if (IntegerOp.shift? op.text).isSome then sign x signed
      else do
        let signed ← sign y signed
        guard (commonArithmetic op.text)
        sign x signed
    | .call {text := "if word", ..} ⟨[_,x,y]⟩, signed => do sign y (← sign x signed)
    | _, _ => none

def contextualInteger (e : Expr) := (literalSign? e).isSome

/-- A resolved, nonnegative endpoint preserves its digits on conversion
    to a word. Keep the constructor when the peer needs its type. -/
@[inline] def wordPeer? {m} [Monad m] (resolve : Token → m (Option String))
    (e other : Expr) (peer : m String) : m (Option Nat) := do
  let value ← match e with
    | .call t ⟨[.call {role := .integer ty, ..} ⟨[.literal _ n]⟩]⟩ => do
      let some rep := StaticWord.integer? ty | return none
      unless n ≤ (Core.IntDomain.full rep).hi && (← resolve t) == some "word" do return none
      pure (some n)
    | _ => pure (wordConstant? e)
  if value.isNone || contextualInteger other || (wordConstant? other).isSome then return none
  return if (← peer) == "word" then value else none

/-- Default for an integer literal expression before a peer or receiver supplies a width. -/
def integerDefault? (e : Expr) :=
  (literalSign? e).map fun signed => if signed then "i64" else "word"

private def untyped : Expr → Bool
  | .boolean .. => true
  | e => contextualInteger e

def RecordShapes.operandType (shapes : RecordShapes) (lhs rhs : Expr)
    (left right : String) (widen := true) : String := Id.run do
  if left == right || right == "bool" then
    return if left == "word" || shapes.fixedInteger left then left else (shapes.floatName? left).getD "word"
  let b := untyped rhs
  -- A literal on the right needs no second traversal of a typed prefix.
  if b && shapes.fixedInteger left then return left
  let a := untyped lhs || left == "bool"
  if widen && !a && !b then
    if let some (ty,_) := shapes.widerOperand? right left then return ty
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

/-- A pair of unsigned literal bounds can compare a single encoded
    subject. Dynamic bounds preserve distinct types and operand widths. -/
def RecordShapes.intervalPeer? (shapes : RecordShapes) (args : Array Expr) (types : Array String)
    (receives : Array Bool) : Option String := Id.run do
  if (args[1]! matches .literal ..) && (args[2]! matches .literal ..) && !shapes.canBeNegative types[0]! then return none
  let expression := (args.zip receives).any fun (e,b) => b && !integerAtom e
  let eligible := fun ty => shapes.fixedInteger ty && (expression || (shapes.widening? ty "word").isNone)
  let fixed := (types.zip receives).filterMap fun (ty,b) => if b then none else some ty
  let some ty := fixed.find? eligible | return types.find? eligible
  if fixed.size == 2 && fixed[0]! != fixed[1]! then
    return shapes.commonInteger? fixed <|> some ty
  return some ty

/-- The receiver supplies precision to decimal literals. Integer
    selections keep the common operand width unless both arms are untyped. -/
def RecordShapes.selectionType? (shapes : RecordShapes) (a b : Expr)
    (x y : String) (context : Option String := none) : Option String := do
  if let some ty := context.bind shapes.floatName? <|> shapes.floatPair? x y then return ty
  if let some ty := context.filter shapes.fixedInteger then
    if (contextualInteger a || x == "bool") && (contextualInteger b || y == "bool") then
      if (x == "i64" || y == "i64") && !shapes.canBeNegative ty then return "i64"
      return ty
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
