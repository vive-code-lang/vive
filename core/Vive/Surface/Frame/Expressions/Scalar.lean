-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode
import Vive.Core.FieldProjection
import Vive.Core.IR.Word
import Vive.Source.Float
import Vive.Surface.Frame.Expressions.Emit
import Vive.Surface.Frame.Observe
import Vive.Surface.Frame.Conditions
import Vive.Surface.IntegerOp

/-! Scalar arithmetic, comparison and bit operations on evaluated operands. -/

namespace Vive.Surface.Frame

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
  let bit ← freshWord
  let mask ← if masks.size == 1 then pure (toString masks[0]!) else do
    let ready ← freshLabel
    for i in [:masks.size-1] do
      let next ← freshLabel
      emit site ["lt",x,toString (64*(i+1)),"else",next]
      emit site ["set",bit,toString masks[i]!]
      jump site ready
      mark site next
    emit site ["set",bit,toString masks.back!]
    mark site ready
    pure bit
  emit site ["shr",bit,mask,x]
  emit site ["and",bit,bit,"1"]
  return bit

private def integerPredicate (site : Site) : Compile (String → String → String → Compile String) := do
  let pred ← freshSlot "bool"
  let flag ← freshWord
  return fun op x y => do
    emit site ["int." ++ op,pred,x,y]
    emit site ["bool-word",flag,pred]
    return flag

/-- Each comparison consumes the flag immediately, so the next one can
    write the same predicate without changing either operand. -/
def memberTest (site : Site) (typed : Bool) : Compile (String → String → String → List String → Compile Unit) := do
  unless typed do return fun op x y edge => emit site ([op,x,y] ++ edge)
  let test ← integerPredicate site
  return fun op x y edge => do
    let (x,y) ← if op == "eq" then pure (x,y)
      else (← get).shapes.integerOperands x y (← placeType x) (← placeType y) (promoteInteger site)
    emit site (["eq",← test op x y,"1"] ++ edge)

/-- Read the subject even when only the miss edge is reachable. -/
def emptySet (site : Site) (x : String) (edge : List String) : Compile Unit :=
  emit site (["lt",x,"0"] ++ match edge with | ["->",_,no] => ["->",no,no] | _ => edge)

def testSet (site : Site) (signed : Bool) (x : String) (members : Array String)
    (hit : Option String) (edge : List String) : Compile Unit := do
  let some last := members.back? | emptySet site x edge
  let yes ← hit.elim freshLabel pure
  let test ← memberTest site signed
  for member in members.pop do
    let next ← freshLabel
    test "eq" x member ["->",yes,next]
    mark site next
  test "eq" x last edge
  if hit.isNone then mark site yes

def byteSet (site : Site) (x : String) (literal : Token) (yes : Option String) (refusal edge : List String) : Compile Unit := do
  let data ← liftM <| Core.ByteLiterals.decode literal.text
  let masks := byteMasks data
  -- If testing the members needs no more comparisons than locating a
  -- mask, use the same short-circuit chain as a list of word literals.
  if data.size ≤ masks.size then
    testSet site false x (data.map toString) yes edge
  else
    -- Core shifts wrap their count. Check the group before indexing its bits.
    emit site (["lt",x,toString (64*masks.size)] ++ refusal)
    let bit ← byteSetBit site x masks
    emit site (["lt","0",bit] ++ edge)

private def compareSequence (site : Site) (op src : String) (ty : Core.Ty) : Compile String := do
  if let some (opening, count) := Callables.comparisonView? op ty then
    return ← openWholeView site src "bytes" opening count
  let .array n elem := ty | return src
  let view ← freshSlot ((← get).calls.spelling (.slice elem))
  emit site ["slice.open",view,src,"0",toString n,"?"]
  return view

private def comparisonField (site : Site) (row ty : String) (path : List String) (borrow : Bool) : Compile String := do
  let slot ← freshSlot (if borrow then "ref<" ++ ty ++ ">" else ty)
  emit site (Core.FieldProjection.words slot row path borrow)
  if (← get).shapes.boolean ty then boolWord site slot else pure slot

/-- Equality can compare the original encodings. Ordering reflects
    negative magnitudes below the shared zero, between two NaN sentinels. -/
private def numberTest (e : Expr) (swap : Bool) (ty op left right : String) : Compile (String × String × String) := do
  let value := floatResult e.site "word" none
  let (sign,low,inf,high) ← if let some p := (← get).shapes.floatPrecision? ty then
      let top := 2 ^ (p.width - 1)
      pure (toString top, toString (top - 1), toString (p.special * p.unit), pure (toString (2 * top - 1)))
    else do
      let sign ← value "type.msb_mask" [ty]
      let low ← value "sub" [sign,"1"]
      let unit ← value "shl" ["1",← value "type.fraction_bits" [ty]]
      let inf ← value "sub" [sign,unit]
      pure (sign, low, inf, value "type.bit_mask" [ty])
  if left == right then
    let x ← value "fp.bits" [left]
    if op == "lt" then return ("lt",x,x)
    return ("le",← value "and" [x,low],inf)
  if let some rightZero := zeroOnRight? e swap then
    let bits ← value "fp.bits" [if rightZero then left else right]
    let mag ← value "and" [bits,low]
    if op == "eq" then return ("le",mag,"0")
    -- For numbers, bits > sign means x < 0 and bits ≤ sign means x ≥ 0.
    -- Flip the sign to test x > 0 or x ≤ 0.
    let strict := op == "lt"
    let raw ← if rightZero == strict then pure bits else value "xor" [bits,sign]
    let key ← value "select.lt" [inf,mag,if strict then "0" else toString wordMax,raw]
    return if strict then ("lt",sign,key) else ("le",key,sign)
  if op == "eq" then
    let x ← value "fp.bits" [left]
    let y ← value "fp.bits" [right]
    let both ← value "and" [← value "or" [x,y],low]
    -- Equal encodings must be ordered. Unequal encodings can match only at zero.
    let limit ← value "select.eq" [x,y,inf,"0"]
    return ("le",both,limit)
  let key := fun x nan => do
    let bits ← value "fp.bits" [x]
    let mag ← value "and" [bits,low]
    let pos ← value "add" [sign,mag]
    let neg ← value "sub" [sign,mag]
    let ordered ← value "select.lt" [bits,sign,pos,neg]
    value "select.lt" [inf,mag,nan,ordered]
  return (op,← key left (← high), ← key right "0")

private def leafOperands (e : Expr) (cmp : Comparison) (x y : String) (direct := false) : Compile (String × String × String) := do
  let site := e.site
  let left ← placeType x
  let right ← placeType y
  if cmp.op matches .eq then
    let storage := (← get).calls.storageType?
    if let some ty := left.bind storage then
      if ty matches .host .text then return ("str-eq",x,y)
      let shape := Callables.comparableSequence?
      if let some left := shape ty then
        let some right := (right.bind storage).bind shape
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
  let shapes := (← get).shapes
  let (x,y) ← shapes.integerOperands x y left right (promoteInteger site)
  let (op,l,r) := cmp.operands x y
  if let some ty := left.bind shapes.floatName? then
    unless left == right || right.bind shapes.floatName? == some ty do
      let other := right.getD "word"
      syntaxP <| parseError (site.token y) "S_TYPE" s!"Floating comparisons need the same precision. Convert {ty} or {other} explicitly."
    if (← get).logical.arithmetic.ambient then return ("eq",← ambient site ty op [l,r] "word","1")
    return ← numberTest e cmp.swapped ty op l r
  if !direct then
    if ← [x,y].anyM (fun z => return (← integerType? z).isSome) then
      let test ← integerPredicate site
      return ("eq",← test op l r,"1")
  return (op,l,r)

/-- All comparison contexts share the same typed predicate, including guards
    with a single refusal edge and comparisons used as values. -/
def predicateOperands (e : Expr) (cmp : Comparison) (x y : String) (direct := false) : Compile (String × String × String) := do
  unless cmp.op matches .eq do return ← leafOperands e cmp x y direct
  let some ty ← placeType x | leafOperands e cmp x y direct
  let env ← get
  let product := env.calls.comparableProduct? env.shapes
  let some nominal := product ty | leafOperands e cmp x y direct
  let site := e.site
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
    let (op,left,right) ← leafOperands e cmp a b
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
  let env := (← get).logical.arithmetic.ambient
  if let some precision := (← get).shapes.floatName? from_ then
    if precision == ty then return ← assignSlot s dst x
    if env then return ← ambient s ty ("from_" ++ precision) [x] ty dst
    return ← floatResult s ty dst "fp.convert" [x]
  let source := (← get).shapes.scalar? from_
  unless source.any Core.Ty.admitsInteger do
    problem (s.token ty) "floating conversion expects an integer or float"
  if !env then return ← floatResult s ty dst "fp.of_word" [x]
  let some d := source.bind Core.Ty.intDomain? | problem (s.token ty) "ambient conversion needs a concrete integer type"
  let bits ← if from_ == "word" then pure x else do
    let w ← freshWord
    emit s ["int.bits",w,x]
    pure w
  ambient s ty (floatIntegerLeaf d.rep) [bits] ty dst

def assignChoice (s : Site) (dst : String) (boolean : Bool) (n : String) :=
  if boolean then assignBoolean s (some dst) (n != "0") else assignSlot s (some dst) n

def selectValue (e : Expr) (written : String) (cmp : Comparison) (dst a b yes no : String)
    (boolean : Bool) : Compile Unit := do
  let s := e.site
  let (op,x,y) ← predicateOperands e cmp a b boolean
  let (pass,fail) := if cmp.reversed then (no,yes) else (yes,no)
  if op == "str-eq" then
    let put := assignChoice s dst boolean
    choose s (fun yes no => emit s [op,x,y,"->",yes,no]) (put pass) (put fail)
    return
  -- With two literals there is no integer slot to supply the width.
  -- Word != also uses a literal selection to avoid an extra Boolean constant.
  let viaWord ← if boolean && pass == "0" && op == "eq" then Observe.words a b
    else pure (boolean && x.toNat?.isSome && y.toNat?.isSome)
  let out ← if viaWord then freshWord else pure dst
  Observe.choice written a b out yes no
  if boolean && !viaWord then
    -- Reverse the prepared operands, including their NaN sentinels.
    if pass == "0" && op != "eq" then
      emit s [if op == "lt" then "int.le" else "int.lt",dst,y,x]
    else
      emit s ["int." ++ op,dst,x,y]
      if pass == "0" then
        let one ← freshSlot "bool"
        emit s ["bool-set",one,"true"]
        emit s ["bool-xor",dst,dst,one]
  else
    emit s ["select." ++ op,out,x,y,pass,fail]
    if viaWord then emit s ["int.eq",dst,out,"1"]

private def productLimit (n : Nat) := wordMax / max 1 n

private def wordArithmetic (s : Site) (op : IntegerOp) (x y : String) (dest : Option String) : Compile String := do
  if op matches .wrapShiftL | .wrapShiftR then
    if let some a := x.toNat? then
      if let some b := y.toNat? then
        let shift : Core.IR.Bin := if op == .wrapShiftL then .shl else .shr
        return ← assignSlot s dest (toString (shift.eval a.toUInt64 b.toUInt64))
  let literal := if op == .add || op == .mul then (y.toNat?.map (x,·)) <|> (x.toNat?.map (y,·)) else none
  let checkSum := op == .add && literal.isNone
  let out ← resultPlace (if checkSum then none else dest)
  match op with
  | .div | .rem =>
    let other ← discardedWord
    let (q,r) := if op == .div then (out,other) else (other,out)
    emit s [op.wordOpcode,q,r,x,y,"?"]
    return out
  | .sub => emit s ["le",y,x,"?"]
  | .add | .mul =>
    if let some (input,n) := literal then
      let limit := if op == .add then wordMax - n else productLimit n
      if limit != wordMax then emit s ["le",input,toString limit,"?"]
    else if op == .mul then
      let high ← freshWord
      emit s ["mulhi",high,x,y]
      emit s ["eq",high,"0","?"]
  | .shiftL | .shiftR =>
    let count := y.toNat?
    unless count.any (· < 64) do emit s ["le",y,"63","?"]
    if op == .shiftL then
      let limit ← match count with
        | some n => pure (toString (wordMax >>> (n % 64)))
        | none => do
          let place ← freshWord
          emit s ["shr",place,toString wordMax,y]
          pure place
      emit s ["le",x,limit,"?"]
  | _ => pure ()
  emit s [op.wordOpcode,out,x,y]
  if checkSum then
    emit s ["le",x,out,"?"]
    return ← assignSlot s dest out
  return out

def floatArithmetic (site : Site) (ty op : String) (args : List String) (dest : Option String) : Compile String := do
  if (← get).logical.arithmetic.ambient then return ← ambient site ((← floatName? ty).getD ty) op args ty dest
  floatResult site ty dest ("fp." ++ op) args

def arithmetic (t : Token) (x y : String) (dest : Option String := none)
    (expected : Option String := none) (wordOnly := false) : Compile String := do
  let s := t.toSite
  if let some ty ← floatType? x then
    let some op := IEEE.Binary.ofSymbol? t.text
      | problem t "expected a floating arithmetic operator"
    return ← floatArithmetic s ty op.spelling [x,y] dest
  let some parsed := IntegerOp.parse? t.text | problem t "expected an integer operator"
  let op := if (← get).logical.arithmetic.word == .wrapping then parsed.wrapping else parsed
  let checked := op matches .add | .sub | .mul | .div | .rem | .shiftL | .shiftR
  if !wordOnly then
    let types := (← get).shapes
    let left ← placeType x
    let right ← placeType y
    let context := (← dest.mapM placeType).join <|> expected
    if let some ty := context.filter types.boolean then
      conversionError t (dest.getD anonymousResult) ty s!"'{t.text}' produces an integer"
    if let some ty := types.fixedOperation? t.text left right context then
      let opcode := op.fixedOpcode
      return ← scalarResult s ty dest expected fun dst => numericChecks s checked do
        emit s ([opcode,dst,x,y] ++ if checked then ["?"] else [])
  numericChecks s checked (Observe.calculate t x y (wordArithmetic s op x y dest))

/-- The byte operation checks the entire field. Its implicit offset must
    still be an exact product in a wrapping arithmetic scope. -/
def cellOffset (site : Site) (width : Nat) (ordinal : String) : Compile String := do
  if width == 1 then return ordinal
  let limit := productLimit width
  if let some n := ordinal.toNat? then
    if n <= limit then return toString (width * n)
  emit site ["le",ordinal,toString limit,"?"]
  arithmetic (site.token "*%") ordinal (toString width) (wordOnly := true)

def fromRawBits (site : Site) (ty : String) (repr : Core.Ty)
    (bits : String) (dest : Option String) (expected : Option String := none) : Compile String :=
  scalarResult site ty dest expected fun dst => do
    if ← isFloatType ty then
      emit site (["fp.from_bits",dst,bits] ++ if repr == .fp .binary64 then [] else ["?"])
    else
      if let some src := (← placeType bits).bind (← get).shapes.bitType? then
        if (encodingWindow? .bits src).isNone then problem (site.token bits) (Core.Requirements.noWidth src)
      let value ← if bits.isNat then assignSlot site (some (← freshWord)) bits else pure bits
      emit site ["int.bits",dst,value]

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
  let rawDest := if part matches .bits then dest else none
  let bits ← if src == .word && !x.isNat then assignSlot field.toSite rawDest x
    else scalarResult field.toSite "word" rawDest none fun dst => do
      let integer := src matches .integer .. | .octet || (src matches .var _ && (← get).shapes.isInteger src.spelling)
      let op := if src == .word then "set" else if integer then "int.bits" else "fp.bits"
      emit field.toSite [op,dst,x]
  let op := bitOperation field.toSite
  let some (start,width) := encodingWindow? part src | do
    let .var n := src | problem field "expected a fixed-width representation"
    let shift ← freshWord
    let top := part matches .msb
    let s := field.toSite
    emit s ["type.bit_width",shift,n]
    emit s [if top then "sub" else "shr",shift,shift,"1"]
    if !(part matches .low) then emit s ["shr",bits,bits,shift]
    if top then return ← op "&" bits "1" dest
    emit s ["shl",shift,"1",shift]
    emit s ["sub",shift,shift,"1"]
    return ← op "&" bits shift dest
  let mask := start + width < 64
  let direct := if mask then none else dest
  let high ← if start == 0 then pure bits else op ">>" bits (toString start) direct
  if mask then return ← op "&" high (toString (2 ^ width - 1 : Nat)) dest
  return high

end Expressions

end Vive.Surface.Frame
