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
  if dom.lower != -(2^63) then emit site ["le",toString (dom.lower + signBit).toNat,bias,"else",← refusal site]
  if dom.upper != 2^63-1 then emit site ["le",bias,toString (dom.upper + signBit).toNat,"else",← refusal site]

/-- Guard the physical carrier at a source boundary. Signed values are represented
    in two's complement; toggling the sign bit orders them as unsigned words. -/
def guardScalar (site : Site) (ty : Ty) (home : String) : Emit Unit := do
  if ty == .named "Bool" then
    emit site ["le",home,"1","else",← refusal site]
    return
  let some dom := (← read).types.domain ty | return
  if dom.lower < 0 then return ← signedGuard site home dom
  if dom.lower != 0 then emit site ["le",toString dom.lower,home,"else",← refusal site]
  if dom.upper != wordMax then emit site ["le",home,toString dom.upper,"else",← refusal site]

def guardResult (site : Site) (ty : Ty) (v : Value) : Emit Value := do
  let some dom := (← read).types.domain ty | return v
  if let some _ := v.literal then return v
  if dom.lower < 0 then
    signedGuard site v.operand dom
    return v
  let low := dom.lower.toNat
  let high := dom.upper.toNat
  if low ≤ v.lower && v.upper ≤ high then return v
  if v.lower < low then emit site ["le",toString low,v.operand,"else",← refusal site]
  if high < v.upper then emit site ["le",v.operand,toString high,"else",← refusal site]
  return {v with lower := max low v.lower, upper := min high v.upper}

/-- Changing signedness requires a representable mathematical value before
    the target's nominal range can be checked. -/
def convertWord (site : Site) (source target : Ty) (v : Value) : Emit Value := do
  let env := (← read).types
  if v.upper ≥ signBit && signed (env.domain source) != signed (env.domain target) then
    emit site ["le",v.operand,toString (signBit-1),"else",← refusal site]
  guardResult site target v

def biased (s : Site) (v : String) : Emit String := do
  let r ← slot
  emit s ["xor",r,v,sign]
  return r

end Vive.Surface.Lowering
