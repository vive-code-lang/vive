-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode
import Vive.Core.FieldProjection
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
  emit site ["int." ++ op,pred,x,y]
  boolWord site pred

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

private def compareSequence (site : Site) (op src : String) (ty : Core.Ty) : Compile String := do
  if let some (opening, count) := Callables.comparisonView? op ty then
    return ← openWholeView site src "bytes" opening count
  let .array n elem := ty | return src
  let view ← freshSlot (Core.Ty.slice elem).spelling
  emit site ["slice.open",view,src,"0",toString n,"?"]
  return view

private def comparisonField (site : Site) (row ty : String) (path : List String) (borrow : Bool) : Compile String := do
  let slot ← freshSlot (if borrow then "ref<" ++ ty ++ ">" else ty)
  emit site (Core.FieldProjection.words slot row path borrow)
  if (← get).shapes.boolean ty then boolWord site slot else pure slot

/-- Equality can compare the original encodings. Ordering reflects
    negative magnitudes below the shared zero, between two NaN sentinels. -/
private def numberTest (s : Site) (ty op left right : String) : Compile (String × String × String) := do
  let value := floatResult s "word" none
  let (sign,low,inf,high) ← if let some p := (← get).shapes.floatPrecision? ty then
      let top := 2 ^ (p.width - 1)
      pure (toString top, toString (top - 1), toString (p.special * p.unit), pure (toString (2 * top - 1)))
    else do
      let sign ← value "type.msb_mask" [ty]
      let low ← value "sub" [sign,"1"]
      let unit ← value "shl" ["1",← value "type.fraction_bits" [ty]]
      let inf ← value "sub" [sign,unit]
      pure (sign, low, inf, value "type.bit_mask" [ty])
  if op == "eq" then
    let x ← value "fp.bits" [left]
    let y ← value "fp.bits" [right]
    let mag ← value "and" [x,low]
    let both ← value "and" [← value "or" [x,y],low]
    let nan ← value "select.lt" [inf,mag,"1","0"]
    let same ← value "select.eq" [x,y,"1","0"]
    let zeros ← value "select.eq" [both,"0","1","0"]
    -- Both flags are bits. A match needs equal encodings or two zeros,
    -- and the left encoding must be ordered.
    return ("lt",nan,← value "or" [same,zeros])
  let key := fun x nan => do
    let bits ← value "fp.bits" [x]
    let mag ← value "and" [bits,low]
    let pos ← value "add" [sign,mag]
    let neg ← value "sub" [sign,mag]
    let ordered ← value "select.lt" [bits,sign,pos,neg]
    value "select.lt" [inf,mag,nan,ordered]
  return (op,← key left (← high), ← key right "0")

private def leafOperands (site : Site) (cmp : Comparison) (x y : String) (direct := false) : Compile (String × String × String) := do
  let left ← placeType x
  let right ← placeType y
  if cmp.op matches .eq then
    if let some ty := left then
      if (← get).calls.hostType? ty == some .text then return ("str-eq",x,y)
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
  if let some ty ← floatType? x then
    unless (← floatType? y) == some ty do
      let other := right.getD "word"
      syntaxP <| parseError (site.token y) "S_TYPE" s!"Floating comparisons need the same precision. Convert {ty} or {other} explicitly."
    if (← get).ambientArithmetic then return ("eq",← ambient site ty op [l,r] "word","1")
    return ← numberTest site ty op l r
  if !direct && ((← integerType? x).isSome || (← integerType? y).isSome) then
    return ("eq",← integerPredicate site op l r,"1")
  return (op,l,r)

/-- All comparison contexts share the same typed predicate, including guards
    with a single refusal edge and comparisons used as values. -/
def predicateOperands (site : Site) (cmp : Comparison) (x y : String) (direct := false) : Compile (String × String × String) := do
  unless cmp.op matches .eq do return ← leafOperands site cmp x y direct
  let some ty ← placeType x | leafOperands site cmp x y direct
  let env ← get
  let product := env.calls.comparableProduct? env.shapes
  let some nominal := product ty | leafOperands site cmp x y direct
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

private def signedToFloat (s : Site) (ty raw : String) (dst : Option String) : Compile String := do
  -- int.bits into a word sign-extends the input. The smaller of raw
  -- and its modular negative is the magnitude, even at i64.min.
  let mag ← freshWord
  emit s ["sub",mag,"0",raw]
  emit s ["select.lt",mag,raw,mag,raw,mag]
  let out ← floatResult s ty dst "fp.of_word" [mag]
  let finish ← freshLabel
  emit s ["le",toString (2 ^ 63 : Nat),raw,"else",finish]
  emit s ["fp.neg",out,out]
  mark s finish
  return out

def toFloat (s : Site) (ty x : String) (dst : Option String) : Compile String := do
  let from_ := (← placeType x).getD "word"
  let env := (← get).ambientArithmetic
  if let some precision := (← get).shapes.floatName? from_ then
    if precision == ty then return ← assignSlot s dst x
    if env then return ← ambient s ty ("from_" ++ precision) [x] ty dst
    return ← floatResult s ty dst "fp.convert" [x]
  let source := (← get).shapes.scalar? from_
  let some d := source.bind Core.Ty.intDomain? | do
    let some (.var n) := source
      | problem (s.token ty) "floating conversion expects an integer or float"
    if env then problem (s.token ty) "ambient conversion needs a concrete integer type"
    -- The sign test becomes a constant at specialization. Both carriers
    -- cover the corresponding intervals, including widthless domains.
    let signed ← freshWord
    let bits ← freshWord
    let wide ← freshSlot "i64"
    let unsigned ← freshLabel
    let finish ← freshLabel
    emit s ["type.is_signed",signed,n]
    emit s ["eq",signed,"1","else",unsigned]
    emit s ["int.cast",wide,x,"?"]
    emit s ["int.bits",bits,wide]
    let out ← signedToFloat s ty bits dst
    jump s finish
    mark s unsigned
    emit s ["int.cast",bits,x,"?"]
    emit s ["fp.of_word",out,bits]
    mark s finish
    return out
  let bits ← if from_ == "word" then pure x else do
    let w ← freshWord
    emit s ["int.bits",w,x]
    pure w
  if env then return ← ambient s ty (floatIntegerLeaf d.rep) [bits] ty dst
  if d.lo >= 0 then return ← floatResult s ty dst "fp.of_word" [bits]
  signedToFloat s ty bits dst

/-- A floating argument to an explicit integer conversion has a
    mathematical sign and a truncated magnitude. Use a signed carrier
    for negative inputs so the final checked cast sees the exact value. -/
def castNumber (s : Site) (dst src : String) : Compile Unit := do
  let ctx ← get
  match ctx.shapes.castInput ctx.calls.storageType? (← placeType src) (← placeType dst) with
  | .integer r => readInteger s dst src r
  | .floating ty => numericChecks s true do
    let le := fun x y => emit s ["le",x,y,"?"]
    let value := floatResult s "word" none
    let (raw,sign,aligned,shift) ← ctx.shapes.significand ty src value le
    let cast := fun x => emit s ["int.cast",dst,x,"?"]
    let positive ← freshLabel
    let neg ← freshLabel
    let done_ ← freshLabel
    let n ← value "set" ["0"]
    emit s ["lt",shift,"64","else",positive]
    emit s ["shr",n,aligned,shift]
    emit s ["lt",raw,sign,"else",neg]
    mark s positive
    cast n
    jump s done_
    mark s neg
    le n (toString (2 ^ 63 : Nat))
    let bits ← value "sub" ["0",n]
    cast (← floatResult s "i64" none "int.bits" [bits])
    mark s done_

def selectValue (s : Site) (written : String) (cmp : Comparison) (dst a b : String) (yes no : Nat)
    (boolean : Bool) : Compile Unit := do
  let (op,x,y) ← predicateOperands s cmp a b boolean
  let (pass,fail) := if cmp.reversed then (no,yes) else (yes,no)
  if op == "str-eq" then
    let put := fun n : Nat => if boolean then assignBoolean s (some dst) (n != 0) else assignSlot s (some dst) (toString n)
    choose s (fun yes no => emit s [op,x,y,"->",yes,no]) (put pass) (put fail)
  else if boolean && !(← Observe.words a b) then
    -- Reverse the prepared operands, including their NaN sentinels.
    if pass == 0 && op != "eq" then
      emit s [if op == "lt" then "int.le" else "int.lt",dst,y,x]
    else
      emit s ["int." ++ op,dst,x,y]
      if pass == 0 then
        let one ← freshSlot "bool"
        emit s ["bool-set",one,"true"]
        emit s ["bool-xor",dst,dst,one]
  else
    -- Keep the word selection for its independent lexical predicate proof.
    let out ← if boolean then freshWord else pure dst
    Observe.choice written a b out yes no
    emit s ["select." ++ op,out,x,y,toString pass,toString fail]
    if boolean then emit s ["int.eq",dst,out,"1"]

private def checkProduct (s : Site) (x y : String) : Compile Unit := do
  let high ← freshWord
  emit s ["mulhi",high,x,y]
  emit s ["eq",high,"0","?"]

private def wordArithmetic (s : Site) (op : IntegerOp) (x y : String) (dest : Option String) : Compile String := do
  -- Checked addition observes the sum before it can publish the assignment.
  let out ← resultPlace (if op == .add then none else dest)
  match op with
  | .div | .rem =>
    let other ← freshWord
    let (q,r) := if op == .div then (out,other) else (other,out)
    emit s [op.wordOpcode,q,r,x,y,"?"]
    return out
  | .sub => emit s ["le",y,x,"?"]
  | .mul => checkProduct s x y
  | .shiftL | .shiftR =>
    unless y.toNat?.any (· < 64) do emit s ["le",y,"63","?"]
    if op == .shiftL then
      let limit ← freshWord
      emit s ["shr",limit,toString wordMax,y]
      emit s ["le",x,limit,"?"]
  | _ => pure ()
  emit s [op.wordOpcode,out,x,y]
  if op == .add then
    emit s ["le",x,out,"?"]
    return ← assignSlot s dest out
  return out

def floatArithmetic (site : Site) (ty op : String) (args : List String) (dest : Option String) : Compile String := do
  if (← get).ambientArithmetic then return ← ambient site ty op args ty dest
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
    if let some ty := types.fixedOperation? t.text left right context then
      let opcode := op.fixedOpcode
      return ← scalarResult s ty dest expected fun dst => numericChecks s checked do
        emit s ([opcode,dst,x,y] ++ if checked then ["?"] else [])
  numericChecks s checked (Observe.calculate t x y (wordArithmetic s op x y dest))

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
