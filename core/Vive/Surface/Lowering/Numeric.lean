-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lowering.Emit

namespace Vive.Surface.Lowering

private def signBit := 2^63
private def sign := toString signBit

def signed (dom : Option NumericDomain) := dom.any (fun d => d.lower < 0)

def signedGuard (site : Site) (n : String) (dom : NumericDomain) : Emit Unit := do
  if dom.lower == -(2^63) && dom.upper == 2^63-1 then return
  let bias ← slot
  emit site ["xor",bias,n,sign]
  if dom.lower != -(2^63) then emit site ["le",toString (dom.lower + signBit).toNat,bias,"else",← refusal]
  if dom.upper != 2^63-1 then emit site ["le",bias,toString (dom.upper + signBit).toNat,"else",← refusal]

/-- Guard the physical carrier at a source boundary. Signed values are represented
    in two's complement; toggling the sign bit orders them as unsigned words. -/
def guardScalar (site : Site) (ty : Ty) (home : String) : Emit Unit := do
  if ty == .named "Bool" then
    emit site ["le",home,"1","else",← refusal]
    return
  let some dom := (← read).types.domain ty | return
  if dom.lower < 0 then return ← signedGuard site home dom
  if dom.lower != 0 then emit site ["le",toString dom.lower,home,"else",← refusal]
  if dom.upper != wordMax then emit site ["le",home,toString dom.upper,"else",← refusal]

def guardResult (site : Site) (ty : Ty) (v : Value) : Emit Value := do
  let some dom := (← read).types.domain ty | return v
  if let some _ := v.literal then return v
  if dom.lower < 0 then
    signedGuard site v.operand dom
    return v
  let low := dom.lower.toNat
  let high := dom.upper.toNat
  if low ≤ v.lower && v.upper ≤ high then return v
  if v.lower < low then emit site ["le",toString low,v.operand,"else",← refusal]
  if high < v.upper then emit site ["le",v.operand,toString high,"else",← refusal]
  return {v with lower := max low v.lower, upper := min high v.upper}

def biased (s : Site) (v : String) : Emit String := do
  let r ← slot
  emit s ["xor",r,v,sign]
  return r

private def magnitude (s : Site) (x : String) : Emit (String × String) := do
  let sg ← slot
  let mag ← slot
  emit s ["sar",sg,x,"63","64"]
  emit s ["xor",mag,x,sg]
  emit s ["sub",mag,mag,sg]
  return (sg,mag)

def signedArithmetic (t : Token) (x y : String) : Emit Value := do
  let s := t.toSite
  let r ← slot
  match t.text with
  | "+" | "-" =>
    let add := t.text == "+"
    let a ← slot; let b ← slot
    emit s [if add then "add" else "sub",r,x,y]
    emit s ["xor",a,x,if add then r else y]
    emit s ["xor",b,if add then y else x,r]
    emit s ["and",a,a,b]
    emit s ["lt",a,sign,"else",← refusal]
  | "*" =>
    let high ← slot; let sg ← slot; let correction ← slot
    emit s ["mul",r,x,y]; emit s ["mulhi",high,x,y]
    for (a,b) in [(x,y),(y,x)] do
      emit s ["sar",sg,a,"63","64"]; emit s ["and",correction,sg,b]
      emit s ["sub",high,high,correction]
    emit s ["sar",sg,r,"63","64"]; emit s ["eq",high,sg,"else",← refusal]
  | "/" | "%" =>
    let (sx,mx) ← magnitude s x
    let (sy,my) ← magnitude s y
    let q ← slot; let m ← slot
    emit s ["divmod",q,m,mx,my,"else",← refusal]
    let quotient := t.text == "/"
    let mut sg := sx
    if quotient then
      sg ← slot
      let bound ← slot
      emit s ["xor",sg,sx,sy]; emit s ["or",bound,sg,toString (signBit-1)]
      emit s ["le",q,bound,"else",← refusal]
    emit s ["xor",r,if quotient then q else m,sg]
    emit s ["sub",r,r,sg]
  | "<<" | ">>" =>
    emit s ["le",y,"63","else",← refusal]
    if t.text == ">>" then emit s ["sar",r,x,y,"64"]
    else
      let recovered ← slot
      emit s ["shl",r,x,y]; emit s ["sar",recovered,r,y,"64"]
      emit s ["eq",recovered,x,"else",← refusal]
  | "&" | "^" | "|" => emit s [if t.text == "&" then "and" else if t.text == "^" then "xor" else "or",r,x,y]
  | _ => problem s "S_TYPE" "invalid signed arithmetic operation"
  return {operand := r}

end Vive.Surface.Lowering
