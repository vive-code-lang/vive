-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Operands
import Vive.IEEE
import Vive.IEEE.Decimal

/-! Typed scalar operators resolve against the declared or inferred
    places. Fixed-integer operations carry the failure behavior of the
    selected width. Float operations keep their typed Core operands. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site Token Expr Comparison)

def fixedPlace? (x : String) : Read (Option String) := do
  let some ty ← typeOf x | return none
  if ← fixed ty then return some ty else return none

def fixedDestination? (dst : Option String) : Read (Option String) := do
  if let some x := dst then fixedPlace? x else pure none

def floatPlace? (x : String) : Read (Option String) := do
  let some ty ← typeOf x | return none
  floatName? ty

private def floatOp : String → Option (String × IEEE.Binary)
  | "+" => some ("add",.add) | "-" => some ("sub",.sub)
  | "*" => some ("mul",.mul) | "/" => some ("div",.div)
  | _ => none

/-- A closed expression rounds each literal and each operation at the
    destination precision without reading a place or invoking a procedure. -/
private def decimalBits (ctx : Context) (p : IEEE.Precision) : Expr → Option (IEEE.Raw p)
  | .name n | .literal n _ => if n.isBase10 then some (IEEE.ofDecimal p n.text) else none
  | .unary t x => if t.text == "-" then (decimalBits ctx p x).map (IEEE.negate p) else none
  | .binary t x y => do
    let (_,op) ← floatOp t.text
    return op.apply p (← decimalBits ctx p x) (← decimalBits ctx p y)
  | .call t ⟨args⟩ => do
    let op ← floatIntrinsic? ctx {t with text := ← (ctx.targetAt t).toOption}
    match op, args with
    | .sqrt, [x] => return IEEE.sqrt p (← decimalBits ctx p x)
    | .fma, [a,b,c] => return IEEE.fma p (← decimalBits ctx p a) (← decimalBits ctx p b) (← decimalBits ctx p c)
    | _,_ => none
  | _ => none

def decimal (site : Site) (e : Expr) (dst : Option String) : Read String := do
  let slot ← result dst "f64"
  let ctx ← read
  let some widths := (← typeOf slot).bind ctx.source.environment.shapes.floatPrecisions?
    | throw "decimal requires a floating place"
  let some encodings := widths.mapM (fun p => (decimalBits ctx p e).map fun bits => toString bits.toNat)
    | throw "expected a closed decimal expression"
  effect site "fp.from_bits" (slot :: encodings)
  return slot

private def intOp (wrapping : Bool) : String → Option String
  | "+" => some (if wrapping then "int.wrap_add" else "int.add")
  | "-" => some (if wrapping then "int.wrap_sub" else "int.sub")
  | "*" => some (if wrapping then "int.wrap_mul" else "int.mul")
  | "<<" => some (if wrapping then "int.shl" else "int.shift_left")
  | ">>" => some (if wrapping then "int.shr" else "int.shift_right")
  | "/" => some "int.div" | "%" => some "int.rem"
  | "+%" => some "int.wrap_add" | "-%" => some "int.wrap_sub" | "*%" => some "int.wrap_mul"
  | "&" => some "int.and" | "|" => some "int.or" | "^" => some "int.xor"
  | "<<%" => some "int.shl" | ">>%" => some "int.shr"
  | _ => none

private def typed (site : Site) (dst : Option String) (ty op : String) (args : List String) : Read String := do
  let out ← result dst ty
  let checked := (Core.IntFn.parse? op).any (·.checked)
  effect site op (out :: args) (if checked then .propagate else .next)
  return out

def ambient (site : Site) (ty op : String) (args : List String) (out : String) (dst : Option String) : Read String := do
  let (worker,_) ← intern .ambient (ty ++ "_" ++ op)
  let tmp ← resultSlot site out
  effect site "call" (worker.stem :: args ++ [tmp]) .propagate
  let some dest := dst | return tmp
  publishValue site tmp dest
  return dest

def floatArithmetic (site : Site) (ty op : String) (args : List String) (dst : Option String) : Read String := do
  if (← get).scope.ambient then return ← ambient site ty op args ty dst
  typed site dst ty ("fp." ++ op) args

def integerOperands (site : Site) (a b : String) : Read (String × String) := do
  let shapes := (← read).source.environment.shapes
  shapes.integerOperands a b (← typeOf a) (← typeOf b) fun src ty domain => do
    let out ← temporary ty
    integerInto site (some domain) out src
    return out

def calculate (t : Token) (a b : String) (dst : Option String)
    (expected : Option String := none) : Read String := do
  let (b,a) ← if Surface.Frame.commonArithmetic t.text then integerOperands t.toSite b a else pure (b,a)
  if let some ty ← floatPlace? a then
    let some (op,_) := floatOp t.text | throw s!"unknown floating operator '{t.text}'"
    return ← floatArithmetic t.toSite ty op [a,b] dst
  let types := (← read).source.environment.shapes
  let left ← typeOf a
  let right ← typeOf b
  let context := (← dst.mapM typeOf).join <|> expected
  let op? := intOp ((← read).source.body.logical.arithmetic.word == .wrapping) t.text
  let checked := (op?.bind Core.IntFn.parse?).any (·.checked)
  if let some ty := types.fixedOperation? t.text left right context then
    let some op := op? | throw s!"unknown integer operator '{t.text}'"
    return ← receiveNumber t.toSite ty dst expected fun slot => numericChecks t.toSite checked do
      effect t.toSite op [slot,a,b] (if checked then .propagate else .next)
  numericChecks t.toSite checked (arithmetic t a b dst)

def minus (t : Token) (a : String) (dst expected : Option String) : Read String := do
  if let some ty ← floatPlace? a then return ← typed t.toSite dst ty "fp.neg" [a]
  calculate t "0" a dst (expected := expected)

private def compareSequence (site : Site) (op place : String) (ty : Core.Ty) : Read String := do
  if let some (opening, count) := Vive.Surface.Frame.Callables.comparisonView? op ty then
    return ← openWholeView site place "bytes" opening count
  let .array n elem := ty | return place
  let view ← temporary ((← read).calls.spelling (.slice elem))
  effect site "slice.open" [view,place,"0",toString n] .propagate
  return view

def castNumber (site : Site) (dst src : String) : Read Unit := do
  let ctx ← read
  match ctx.source.environment.shapes.castInput ctx.calls.storageType? (← typeOf src) (← typeOf dst) with
  | .integer r => readInteger site dst src r
  | .floating ty => numericChecks site true do
    let le := fun x y => effect site "le" [x,y] .propagate
    let word := typed site none "word"
    let (raw,sign,aligned,shift) ← ctx.source.environment.shapes.significand ty src word le
    let positive ← label
    let negative ← label
    let done_ ← label
    let magnitude ← word "set" ["0"]
    effect site "lt" [shift,"64"] (.otherwise positive)
    effect site "shr" [magnitude,aligned,shift]
    effect site "lt" [raw,sign] (.otherwise negative)
    mark site positive
    effect site "int.cast" [dst,magnitude] .propagate
    goto site done_
    mark site negative
    le magnitude (toString (2 ^ 63 : Nat))
    let neg ← word "sub" ["0",magnitude]
    let signed ← typed site none "i64" "int.bits" [neg]
    effect site "int.cast" [dst,signed] .propagate
    mark site done_

private def orderedTest (s : Site) (ty op l r : String) : Read (String × String × String) := do
  let word := typed s none "word"
  let (sign,low,infinity,ceiling) ← match (← read).source.environment.shapes.floatPrecision? ty with
    | some p =>
      let sign := (IEEE.zero p true).toNat
      pure (toString sign, toString (sign - 1), toString (IEEE.infinity p false).toNat, pure (toString (2^p.width - 1)))
    | none => do
      let sign ← word "type.msb_mask" [ty]
      let low ← word "sub" [sign,"1"]
      let fraction ← word "type.fraction_bits" [ty]
      let inf ← word "sub" [sign,← word "shl" ["1",fraction]]
      pure (sign, low, inf, word "type.bit_mask" [ty])
  if op == "eq" then
    let x ← word "fp.bits" [l]
    let y ← word "fp.bits" [r]
    let magnitude ← word "and" [x,low]
    let either ← word "and" [← word "or" [x,y],low]
    let unordered ← word "select.lt" [infinity,magnitude,"1","0"]
    let identical ← word "select.eq" [x,y,"1","0"]
    let zero ← word "select.eq" [either,"0","1","0"]
    return ("lt",unordered,← word "or" [identical,zero])
  let rank := fun x unordered => do
    let raw ← word "fp.bits" [x]
    let magnitude ← word "and" [raw,low]
    let above ← word "add" [sign,magnitude]
    let below ← word "sub" [sign,magnitude]
    let ordered ← word "select.lt" [raw,sign,above,below]
    word "select.lt" [infinity,magnitude,unordered,ordered]
  return (op,← rank l (← ceiling), ← rank r "0")

private def leafOperands (site : Site) (cmp : Comparison) (a b : String) (direct := false) : Read (String × String × String) := do
  let (a,b) ← integerOperands site a b
  let (operator, l, r) := cmp.operands a b
  if let some ty ← floatPlace? a then
    unless (← floatPlace? b) == some ty do throw "incompatible floating operands"
    if (← get).scope.ambient then return ("eq",← ambient site ty operator [l,r] "word" none,"1")
    return ← orderedTest site ty operator l r
  if operator == "eq" then
    if let some ty ← typeOf a then
      if (← read).calls.hostType? ty == some .text then return ("str-eq", a, b)
      let shape := (← read).calls.comparableSequence?
      if let some left := shape ty then
        let some right := (← typeOf b).bind shape | throw "expected a second sequence"
        let some op := Vive.Surface.Frame.Callables.comparisonOp? left right
          | throw "incompatible sequence operands"
        let x ← compareSequence site op a left
        let y ← compareSequence site op b right
        let same ← typed site none "word" op [x,y]
        if x != a then effect site "drop" [x]
        if y != b then effect site "drop" [y]
        return ("eq",same,"1")
  if !direct && ((← fixedPlace? a) <|> (← fixedPlace? b)).isSome then
    let test ← typed site none "bool" ("int." ++ operator) [l, r]
    return ("eq", ← boolWord site test, "1")
  return (operator, l, r)

/-- Reconstruct the short-circuit edges from the field order in the
    declaration. Sequence comparisons release their loans on either edge. -/
def operands (site : Site) (cmp : Comparison) (a b : String) (direct := false) : Read (String × String × String) := do
  unless cmp.op matches .eq do return ← leafOperands site cmp a b direct
  let some ty ← typeOf a | leafOperands site cmp a b direct
  let ctx ← read
  let product := ctx.calls.comparableProduct? ctx.source.environment.shapes
  let some kind := product ty | leafOperands site cmp a b direct
  unless (← typeOf b).bind product == some kind do throw "incompatible product operands"
  let fields ← liftM (ctx.calls.productFields ctx.source.environment.shapes ty)
  let same ← temporary
  let miss ← label
  let done_ ← label
  for (path,member) in fields do
    let loan := (ctx.calls.storageType? member).any (· matches .array ..)
    let project := fun parent => do
      let dst ← temporary (if loan then "ref<" ++ member ++ ">" else member)
      effect site (if loan then "borrow.place" else "read.place") (dst :: parent :: path)
      boolWord site dst
    let x ← project a
    let y ← project b
    let (op,left,right) ← leafOperands site cmp x y
    if loan then
      for input in [x,y] do effect site "drop" [input]
    let hit ← label
    effect site op [left,right] (.branch hit miss)
    mark site hit
  effect site "set" [same,"1"]
  goto site done_
  mark site miss
  effect site "set" [same,"0"]
  mark site done_
  return ("eq",same,"1")

end Vive.Compiler.Correspondence.Framed
