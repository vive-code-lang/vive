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
private def decimalBits (p : IEEE.Precision) : Expr → Option (IEEE.Raw p)
  | .name n | .literal n _ => if n.isBase10 then some (IEEE.ofDecimal p n.text) else none
  | .unary t x => if t.text == "-" then (decimalBits p x).map (IEEE.negate p) else none
  | .binary t x y => do
    let (_,op) ← floatOp t.text
    return op.apply p (← decimalBits p x) (← decimalBits p y)
  | .call t ⟨args⟩ => do
    let op ← t.floatIntrinsic?
    match op, args with
    | .sqrt, [x] => return IEEE.sqrt p (← decimalBits p x)
    | .fma, [a,b,c] => return IEEE.fma p (← decimalBits p a) (← decimalBits p b) (← decimalBits p c)
    | _,_ => none
  | _ => none

def decimal (site : Site) (e : Expr) (dst : Option String) : Read String := do
  let slot ← result dst "f64"
  let ctx ← read
  let some widths := (← typeOf slot).bind ctx.source.environment.shapes.floatPrecisions?
    | throw "decimal requires a floating place"
  let some encodings := widths.mapM (fun p => (decimalBits p e).map fun bits => toString bits.toNat)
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
  if (← get).scope.ambient then return ← ambient site ((← floatName? ty).getD ty) op args ty dst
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

private def orderedTest (e : Expr) (swap : Bool) (ty op l r : String) : Read (String × String × String) := do
  let word := typed e.site none "word"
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
  if l == r then
    let raw ← word "fp.bits" [l]
    if op == "lt" then return ("lt",raw,raw)
    return ("le",← word "and" [raw,low],infinity)
  if let some rightZero := Surface.Frame.zeroOnRight? e swap then
    let raw ← word "fp.bits" [if rightZero then l else r]
    let magnitude ← word "and" [raw,low]
    if op == "eq" then return ("le",magnitude,"0")
    let lt := op == "lt"
    let oriented ← if lt != rightZero then word "xor" [raw,sign] else pure raw
    let sentinel := if lt then "0" else toString Surface.wordMax
    let key ← word "select.lt" [infinity,magnitude,sentinel,oriented]
    return if lt then ("lt",sign,key) else ("le",key,sign)
  if op == "eq" then
    let x ← word "fp.bits" [l]
    let y ← word "fp.bits" [r]
    let both ← word "and" [← word "or" [x,y],low]
    let limit ← word "select.eq" [x,y,infinity,"0"]
    return ("le",both,limit)
  let rank := fun x unordered => do
    let raw ← word "fp.bits" [x]
    let magnitude ← word "and" [raw,low]
    let above ← word "add" [sign,magnitude]
    let below ← word "sub" [sign,magnitude]
    let ordered ← word "select.lt" [raw,sign,above,below]
    word "select.lt" [infinity,magnitude,unordered,ordered]
  return (op,← rank l (← ceiling), ← rank r "0")

private def leafOperands (e : Expr) (cmp : Comparison) (a b : String) (direct := false) : Read (String × String × String) := do
  let site := e.site
  let (a,b) ← integerOperands site a b
  let (operator, l, r) := cmp.operands a b
  if let some ty ← floatPlace? a then
    unless (← floatPlace? b) == some ty do throw "incompatible floating operands"
    if (← get).scope.ambient then return ("eq",← ambient site ty operator [l,r] "word" none,"1")
    return ← orderedTest e cmp.swapped ty operator l r
  if operator == "eq" then
    let storage := (← read).calls.storageType?
    if let some ty := (← typeOf a).bind storage then
      if ty matches .host .text then return ("str-eq", a, b)
      let shape := Surface.Frame.Callables.comparableSequence?
      if let some left := shape ty then
        let some right := ((← typeOf b).bind storage).bind shape | throw "expected a second sequence"
        let some op := Vive.Surface.Frame.Callables.comparisonOp? left right
          | throw "incompatible sequence operands"
        let x ← compareSequence site op a left
        let y ← compareSequence site op b right
        let same ← typed site none "word" op [x,y]
        if x != a then effect site "drop" [x]
        if y != b then effect site "drop" [y]
        return ("eq",same,"1")
  if !direct then
    if ← [a,b].anyM (fun z => return (← fixedPlace? z).isSome) then
      let test ← typed site none "bool" ("int." ++ operator) [l, r]
      return ("eq", ← boolWord site test, "1")
  return (operator, l, r)

/-- Reconstruct the short-circuit edges from the field order in the
    declaration. Sequence comparisons release their loans on either edge. -/
def operands (e : Expr) (cmp : Comparison) (a b : String) (direct := false) : Read (String × String × String) := do
  unless cmp.op matches .eq do return ← leafOperands e cmp a b direct
  let some ty ← typeOf a | leafOperands e cmp a b direct
  let ctx ← read
  let product := ctx.calls.comparableProduct? ctx.source.environment.shapes
  let some kind := product ty | leafOperands e cmp a b direct
  let site := e.site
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
    let (op,left,right) ← leafOperands e cmp x y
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
