-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode
import Vive.IEEE
import Vive.IEEE.Decimal
import Vive.Surface.Frame.Expressions.Emit
import Vive.Surface.Frame.Observe

/-! Scalar arithmetic, comparison and bit operations on evaluated operands. -/

namespace Vive.Surface.Frame

def predicateSyntax : Expr → Bool
  | .unary op _ => op.text == "!"
  | .binary op .. => op.text == "&&" || op.text == "||" || (comparison? op.text).isSome
  | .call op _ => membership op.text
  | _ => false

inductive PredicateForm where
  | bits | literals

/-- Only unrestricted integer representations admit int.bits.
    A range can receive both outcomes as literals if both fit. -/
def RecordShapes.predicateForm? (shapes : RecordShapes) (ty : String) : Option PredicateForm := do
  if shapes.boolean ty then return .literals
  guard (shapes.fixedInteger ty)
  let d ← shapes.integerDomain? ty
  if d.unrestricted then return .bits
  guard (d.contains 0 && d.contains 1)
  return .literals

private def contextualInteger : Expr → Bool
  | .literal .. | .boolean .. => true
  | .unary _ x => contextualInteger x
  | .binary _ x y => contextualInteger x && contextualInteger y
  | _ => false

/-- Literals have no source domain and predicates already choose their
    representation from the receiving field. Other integer fields of a
    checked record receive a converted value after evaluation. -/
def RecordShapes.checkedPayload (shapes : RecordShapes) (ty : String) (e : Expr) : Bool :=
  shapes.isInteger ty && !contextualInteger e &&
  !(predicateSyntax e && (shapes.predicateForm? ty).isSome)

namespace Expressions

/-- A byte literal describes a set over the 256 possible byte values. Each
    word holds the membership bits of one consecutive group of 64 values. -/
private def byteMasks (data : Array UInt8) : Array Nat := Id.run do
  let mut masks := #[]
  for byte in data do
    let n := byte.toNat
    while masks.size ≤ n/64 do masks := masks.push 0
    masks := masks.modify (n/64) (fun mask => mask ||| (1 <<< (n%64)))
  return masks

private def byteSetBit (site : Site) (x : String) (masks : Array Nat) : Compile String := do
  let mask ← if masks.size == 1 then pure (toString masks[0]!) else do
    let dst ← freshWord
    let ready ← freshLabel
    for i in [:masks.size-1] do
      let next ← freshLabel
      emit site ["lt",x,toString (64*(i+1)),"else",next]
      emit site ["set",dst,toString masks[i]!]
      jump site ready
      mark site next
    emit site ["set",dst,toString masks.back!]
    mark site ready
    pure dst
  let bit ← freshWord
  emit site ["shr",bit,mask,x]
  emit site ["and",bit,bit,"1"]
  return bit

def integerPredicate (site : Site) (op x y : String) : Compile String := do
  let pred ← freshSlot "bool"
  let bits ← freshWord
  emit site ["int." ++ op,pred,x,y]
  emit site ["bool-word",bits,pred]
  return bits

def memberTest (site : Site) (signed : Bool) (x member : String) (action : List String) : Compile Unit := do
  if signed then
    let pred ← integerPredicate site "eq" x member
    emit site (["eq",pred,"1"] ++ action)
  else emit site (["eq",x,member] ++ action)

def compareMembers (site : Site) (signed : Bool) (x : String) (members : Array String) (hit : String) : Compile Unit := do
  for member in members do
    let next ← freshLabel
    memberTest site signed x member ["->",hit,next]
    mark site next

def byteSet (site : Site) (x : String) (literal : Token) (yes : Option String) (refusal : List String) : Compile Unit := do
  let data ← liftM <| Core.ByteLiterals.decode literal.text
  let masks := byteMasks data
  -- If testing the members needs no more comparisons than locating a
  -- mask, use the same short-circuit chain as a list of word literals.
  if data.size ≤ masks.size then
    let hit ← match yes with | some label => pure label | none => freshLabel
    compareMembers site false x (data.map toString) hit
    emit site (["lt","0","0"] ++ refusal)
    if yes.isNone then mark site hit
  else
    -- Core shifts wrap their count. Check the group before indexing its bits.
    emit site (["lt",x,toString (64*masks.size)] ++ refusal)
    let bit ← byteSetBit site x masks
    emit site (["lt","0",bit] ++ refusal)
    if let some label := yes then jump site label

/-- Evaluate only explicitly constant arithmetic, rounding at each node. -/
private def constantBits (p : IEEE.Precision) (e : Expr) (atom := false) : Compile (IEEE.Raw p) := do
  match e with
  | .name t | .literal t _ =>
    if t.isDecimal || (atom && t.isBase10) then return IEEE.ofDecimal p t.text
  | .unary t x =>
    if t.text == "-" then return IEEE.negate p (← constantBits p x atom)
  | .binary t x y =>
    let ops : List IEEE.Binary := [.add, .sub, .mul, .div]
    if let some op := ops.find? (·.symbol == t.text) then
      return op.apply p (← constantBits p x) (← constantBits p y)
  | _ => pure ()
  problem (e.site.token "") "static expects decimal literals and arithmetic with +, -, * or /"

def floatConstant (t : Token) (e : Expr) (dest : Option String) (atom := false) : Compile String := do
  let out ← match dest with | some x => pure x | none => freshSlot "f64"
  let some p := (← placeType out).bind (← get).shapes.floatPrecision?
    | problem t "decimal literal requires f32 or f64"
  let bits ← constantBits p e atom
  emit t.toSite ["fp.from_bits",out,toString bits.toNat]
  return out

private def compareSequence (site : Site) (op src : String) (ty : Core.Ty) : Compile String := do
  if let some (opening, count) := Callables.comparisonView? op ty then
    return ← openWholeView site src "bytes" opening count
  let .array n elem := ty | return src
  let view ← freshSlot (Core.Ty.slice elem).spelling
  emit site ["slice.open",view,src,"0",toString n,"?"]
  return view

def signedZero? (site : Site) (x : String) : Compile (Option String) := do
  let some ty ← integerType? x | return none
  unless (← get).shapes.signedInteger ty do return none
  return some (← integerPredicate site "eq" x "0")

def zeroOperands (site : Site) (x : String) : Compile (String × String) := do
  if let some zero ← signedZero? site x then return (zero,"1")
  return (x,"0")

private def comparisonField (site : Site) (row ty : String) (path : List String) (borrow : Bool) : Compile String := do
  let slot ← freshSlot (if borrow then "ref<" ++ ty ++ ">" else ty)
  emit site ([if borrow then "borrow.place" else "read.place",slot,row] ++ path)
  return slot

private def leafOperands (site : Site) (cmp : Comparison) (x y : String) : Compile (String × String × String) := do
  let left ← placeType x
  let right ← placeType y
  if cmp.op matches .eq then
    if let some ty := left then
      if ty == "str" then return ("str-eq",x,y)
      let shape := (← get).calls.comparableSequence?
      if let some left := shape ty then
        let some right := right.bind shape
          | problem (site.token y) "sequence equality expects an integer array, slice, byte range or typed window"
        let some op := Callables.comparisonOp? left right
          | problem (site.token y) "compare two byte ranges or two views of the same unrestricted integer type"
        let a ← compareSequence site op x left
        let b ← compareSequence site op y right
        let same ← freshWord
        emit site [op,same,a,b]
        if a != x then emit site ["drop",a]
        if b != y then emit site ["drop",b]
        return ("eq",same,"1")
  let (x,y) ← (← get).shapes.integerOperands x y left right (promoteInteger site)
  let (op,l,r) := cmp.operands x y
  if (← get).ambientArithmetic then
    if let some ty ← floatType? x then
      let pred ← ambient site ty op [l,r] "word"
      return ("eq",pred,"1")
  if (← integerType? x).isSome || (← integerType? y).isSome then
    return ("eq",← integerPredicate site op l r,"1")
  return (op,l,r)

/-- All comparison contexts share the same typed predicate, including guards
    with a single refusal edge and comparisons used as values. -/
def predicateOperands (site : Site) (cmp : Comparison) (x y : String) : Compile (String × String × String) := do
  unless cmp.op matches .eq do return ← leafOperands site cmp x y
  let some ty ← placeType x | leafOperands site cmp x y
  let env ← get
  let product := env.calls.comparableProduct? env.shapes
  let some nominal := product ty | leafOperands site cmp x y
  unless (← placeType y).bind product == some nominal do
    problem (site.token y) "product equality expects the same record type"
  let fields ← match env.calls.productFields env.shapes ty with
    | .ok fields => pure fields
    | .error msg => problem (site.token x) msg
  let same ← freshWord
  let different ← freshLabel
  let done_ ← freshLabel
  for (path,child) in fields do
    let borrow := (env.calls.storageType? child).any (· matches .array ..)
    let a ← comparisonField site x child path borrow
    let b ← comparisonField site y child path borrow
    let (op,left,right) ← leafOperands site cmp a b
    if borrow then
      emit site ["drop",a]
      emit site ["drop",b]
    let next ← freshLabel
    emit site [op,left,right,"->",next,different]
    mark site next
  emit site ["set",same,"1"]
  jump site done_
  mark site different
  emit site ["set",same,"0"]
  mark site done_
  return ("eq",same,"1")

def toFloat (s : Site) (ty x : String) (dst : Option String) : Compile String := do
  let from_ := (← placeType x).getD "word"
  let env := (← get).ambientArithmetic
  if let some precision := (← get).shapes.floatName? from_ then
    if precision == ty then return ← assignSlot s dst x
    if env then return ← ambient s ty ("from_" ++ precision) [x] ty dst
    return ← floatResult s ty dst "fp.convert" [x]
  let some d := (← get).shapes.integerDomain? from_
    | problem (s.token ty) "floating conversion expects an integer or concrete float"
  let bits ← if from_ == "word" then pure x else do
    let w ← freshWord
    emit s ["int.bits",w,x]
    pure w
  if env then return ← ambient s ty (floatIntegerLeaf d.rep) [bits] ty dst
  if d.lo >= 0 then return ← floatResult s ty dst "fp.of_word" [bits]
  -- In an unsigned word of the conversion width, min(x, -x) gives
  -- the magnitude even at the negative endpoint. Round once, then
  -- restore the sign in the result precision.
  let size := max 32 d.rep.bits
  let mask := toString ((2 ^ size : Nat) - 1)
  let raw ← freshWord
  let mag ← freshWord
  emit s ["and",raw,bits,mask]
  emit s ["sub",mag,"0",raw]
  emit s ["and",mag,mag,mask]
  emit s ["select.lt",mag,raw,mag,raw,mag]
  let out ← floatResult s ty dst "fp.of_word" [mag]
  let finish ← freshLabel
  emit s ["le",toString (2 ^ (size - 1) : Nat),raw,"else",finish]
  emit s ["fp.neg",out,out]
  mark s finish
  return out

def selectValue (s : Site) (op dst x y a b : String) : Compile Unit := do
  if op == "str-eq" then
    choose s (fun yes no => emit s [op,x,y,"->",yes,no]) (assignSlot s (some dst) a) (assignSlot s (some dst) b)
  else emit s ["select." ++ op,dst,x,y,a,b]

private def checkProduct (s : Site) (x y : String) : Compile Unit := do
  let high ← freshWord
  emit s ["mulhi",high,x,y]
  emit s ["eq",high,"0","?"]

private def wordArithmetic (t : Token) (op x y : String) (dest : Option String)
    (test : Bool) : Compile String := do
  let s := t.toSite
  -- Checked addition observes the sum before it can publish the assignment.
  let out ← if test then conditionWord else resultPlace (if op == "+" then none else dest)
  if let some cmp := comparison? op then
    let (op,l,r) ← predicateOperands t.toSite cmp x y
    Observe.choice t.text x y out 1 0
    selectValue s op out l r (if cmp.reversed then "0" else "1") (if cmp.reversed then "1" else "0")
    return out
  match op with
  | "+" | "+%" =>
    emit s ["add",out,x,y]
    if op == "+" then
      emit s ["le",x,out,"?"]
      return ← assignSlot s dest out
  | "-" | "-%" =>
    if op == "-" then emit s ["le",y,x,"?"]
    emit s ["sub",out,x,y]
  | "*" | "*%" =>
    if op == "*" then checkProduct s x y
    emit s ["mul",out,x,y]
  | "/" | "%" =>
    let other ← freshWord
    let (q,r) := if op == "/" then (out,other) else (other,out)
    emit s ["divmod",q,r,x,y,"?"]
  | "<<%" | ">>%" => emit s [if op == "<<%" then "shl" else "shr",out,x,y]
  | "<<" | ">>" =>
    if let some count := y.toNat? then
      if count >= 64 then emit s ["le",y,"63","?"]
    else emit s ["le",y,"63","?"]
    if op == "<<" then
      let limit ← freshWord
      emit s ["shr",limit,toString wordMax,y]
      emit s ["le",x,limit,"?"]
    emit s [if op == "<<" then "shl" else "shr",out,x,y]
  | "&" => emit s ["and",out,x,y]
  | "^" => emit s ["xor",out,x,y]
  | "|" => emit s ["or",out,x,y]
  | _ => problem t "unknown word operator"
  return out

def arithmetic (t : Token) (x y : String) (dest : Option String := none)
    (expected : Option String := none) (wordOnly := false) (test := false) : Compile String := do
  let s := t.toSite
  if let some ty ← floatType? x then
    unless (← get).ambientArithmetic && (comparison? t.text).isSome do
      let operation ← match t.text with
        | "+" => pure "add" | "-" => pure "sub" | "*" => pure "mul" | "/" => pure "div"
        | _ => problem t "expected a floating arithmetic operator"
      if (← get).ambientArithmetic then
        return ← ambient s ty operation [x,y] ty dest
      return ← floatResult s ty dest ("fp." ++ operation) [x,y]
  let op := if (← get).logical.any (·.arithmetic.word == .wrapping) &&
      ["+","-","*","<<",">>"].contains t.text then t.text ++ "%" else t.text
  if !wordOnly && (comparison? op).isNone then
    if let some ty := (← integerType? x) <|> (← integerType? y) <|> (← dest.mapM integerType?).join then
      let fn ← match op with
        | "+" => pure "add" | "-" => pure "sub" | "*" => pure "mul"
        | "/" => pure "div" | "%" => pure "rem"
        | "+%" => pure "wrap_add" | "-%" => pure "wrap_sub" | "*%" => pure "wrap_mul"
        | "&" => pure "and" | "^" => pure "xor" | "|" => pure "or"
        | "<<" => pure "shift_left" | ">>" => pure "shift_right"
        | "<<%" => pure "shl" | ">>%" => pure "shr"
        | _ => problem t "expected an integer operator"
      let opcode := "int." ++ fn
      return ← scalarResult s ty dest expected fun dst =>
        emit s ([opcode,dst,x,y] ++ if (Core.IntFn.parse? opcode).any (·.checked) then ["?"] else [])
  Observe.calculate t x y (wordArithmetic t op x y dest test)

/-- The byte operation checks the entire field. Its implicit offset must
    still be an exact product in a wrapping arithmetic scope. -/
def cellOffset (site : Site) (width : Nat) (ordinal : String) : Compile String := do
  if width == 1 then return ordinal
  if let some n := ordinal.toNat? then
    if n <= wordMax / width then return toString (width * n)
  let size := toString width
  let offset ← freshWord
  checkProduct site ordinal size
  arithmetic (site.token "*%") ordinal size (some offset)

def fromRawBits (site : Site) (ty : String) (repr : Core.Ty)
    (bits : String) (dest : Option String) (expected : Option String := none) : Compile String :=
  scalarResult site ty dest expected fun dst =>
    match repr with
    | .fp p => emit site (["fp.from_bits",dst,bits] ++ if p == .binary32 then ["?"] else [])
    | .word => emit site ["set",dst,bits]
    | _ => emit site ["int.bits",dst,bits]

def packedRead (site : Site) (precision : Option IEEE.Precision)
    (dest : Option String) (read : String → Compile Unit) : Compile String := do
  let bits ← if precision.isSome then freshWord else resultPlace dest
  read bits
  let some p := precision | return bits
  fromRawBits site p.spelling (.fp p) bits dest

def bitOperation (site : Site) (symbol x y : String) (dst : Option String) :=
  let t := site.token symbol
  arithmetic t x y dst (wordOnly := true)

def scalarProjection (field : Token) (part : EncodingPart) (src : Core.Ty) (x : String)
    (dest : Option String) : Compile String := do
  let some (start,width) := encodingWindow? part src | problem field "expected a fixed-width representation"
  let mask := start + width < 64
  let direct := if mask then none else dest
  let rawDest := if start == 0 then direct else none
  let bits ← if src == .word then assignSlot field.toSite rawDest x else do
    let dst ← resultPlace rawDest
    let op := if src matches .integer .. | .octet then "int.bits" else "fp.bits"
    emit field.toSite [op,dst,x]
    pure dst
  let op := bitOperation field.toSite
  let high ← if start == 0 then pure bits else op ">>" bits (toString start) direct
  if mask then return ← op "&" high (toString (2 ^ width - 1 : Nat)) dest
  return high

end Expressions

end Vive.Surface.Frame
