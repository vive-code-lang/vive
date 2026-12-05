-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Operands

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
  if ← floating ty then return some ty else return none

def decimal (t : Token) (negative : Bool) (dst : Option String) : Read String := do
  let slot ← result dst "f64"
  let precision ← match ← typeOf slot with
    | some "f32" => pure IEEE.Precision.binary32
    | some "f64" => pure IEEE.Precision.binary64
    | _ => throw "decimal requires a floating place"
  let magnitude := IEEE.ofDecimal precision t.text
  let bits := if negative then IEEE.negate precision magnitude else magnitude
  effect t.toSite "fp.from_bits" [slot, toString bits.toNat]
  return slot

def negative? : Expr → Option String
  | .unary sign (.literal _ n) => if sign.text == "-" then some ("-" ++ toString n) else none
  | _ => none

private def floatOp : String → Option String
  | "+" => some "fp.add" | "-" => some "fp.sub"
  | "*" => some "fp.mul" | "/" => some "fp.div"
  | _ => none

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

private def ambient (site : Site) (ty op a b out : String) (dst : Option String) : Read String := do
  let (worker,_) ← intern "ambient" (ty ++ "_" ++ op)
  let tmp ← temporary out
  effect site "call" [worker.stem,a,b,tmp] .propagate
  scalarResult site tmp dst

def calculate (t : Token) (a b : String) (dst : Option String) : Read String := do
  if let some ty ← floatPlace? a then
    let some op := floatOp t.text | throw s!"unknown floating operator '{t.text}'"
    if (← get).scope.ambient then return ← ambient t.toSite ty (op.drop 3) a b ty dst
    return ← typed t.toSite dst ty op [a, b]
  if let some ty := (← fixedPlace? a) <|> (← fixedPlace? b) <|> (← fixedDestination? dst) then
    let wrapping := (← read).source.body.logical.any (·.arithmetic == .wrapping)
    let some op := intOp wrapping t.text | throw s!"unknown integer operator '{t.text}'"
    return ← typed t.toSite dst ty op [a, b]
  arithmetic t a b dst

def minus (t : Token) (a : String) (dst : Option String) : Read String := do
  if let some ty ← floatPlace? a then return ← typed t.toSite dst ty "fp.neg" [a]
  calculate t "0" a dst

private def compareSlice (site : Site) (place : String) (ty : Core.Ty) : Read String := do
  let .array n elem := ty | return place
  let view ← temporary (Core.Ty.slice elem).spelling
  effect site "slice.open" [view,place,"0",toString n] .propagate
  return view

def operands (site : Site) (cmp : Comparison) (a b : String) : Read (String × String × String) := do
  let (operator, l, r) := cmp.operands a b
  if (← get).scope.ambient then
    if let some ty ← floatPlace? a then return ("eq",← ambient site ty operator l r "word" none,"1")
  if operator == "eq" then
    if let some ty ← typeOf a then
      if ty == "str" then return ("str-eq", a, b)
      let shape := (← read).calls.comparableSequence?
      if let some left := shape ty then
        let some right := (← typeOf b).bind shape | throw "expected a second sequence"
        let x ← compareSlice site a left
        let y ← compareSlice site b right
        let same ← typed site none "word" "slice.equal" [x,y]
        if x != a then effect site "drop" [x]
        if y != b then effect site "drop" [y]
        return ("eq",same,"1")
  if ((← fixedPlace? a) <|> (← fixedPlace? b)).isSome then
    let test ← typed site none "bool" ("int." ++ operator) [l, r]
    return ("eq", ← boolWord site test, "1")
  return (operator, l, r)

end Vive.Compiler.Correspondence.Framed
