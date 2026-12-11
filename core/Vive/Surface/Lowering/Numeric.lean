-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lowering.Emit

namespace Vive.Surface.Lowering

private def signBit := 2^63
private def sign := toString signBit

def signed (dom : Option NumericDomain) := dom.any (fun d => d.lower < 0)

/-- Toggling the sign bit orders sign-extended two's-complement words
    by their mathematical values. -/
private def signedGuard (site : Site) (n : String) (lo hi : Int) : Emit Unit := do
  if lo == -(2^63) && hi == 2^63-1 then return
  let bias ← slot
  emit site ["xor",bias,n,sign]
  if lo != -(2^63) then emit site ["le",toString (lo + signBit).toNat,bias,"else",← refusal site]
  if hi != 2^63-1 then emit site ["le",bias,toString (hi + signBit).toNat,"else",← refusal site]

def guardDomain (site : Site) (domain : Option NumericDomain) (v : Value) : Emit Value := do
  let some d := domain | return v
  if v.literal.isSome then return v
  let lo := d.lower
  let hi := d.upper
  if lo < 0 then
    signedGuard site v.operand lo hi
    return v
  let low := lo.toNat
  let high := hi.toNat
  if low ≤ v.lower && v.upper ≤ high then return v
  if v.lower < low then emit site ["le",toString low,v.operand,"else",← refusal site]
  if high < v.upper then emit site ["le",v.operand,toString high,"else",← refusal site]
  return {v with lower := max low v.lower, upper := min high v.upper}

def guardResult (site : Site) (ty : Ty) (v : Value) : Emit Value := do
  guardDomain site ((← read).types.domain ty) v

/-- A raw argument or result slot has no established bounds. -/
def guardScalar (site : Site) (ty : Ty) (home : String) : Emit Unit := do
  if ty == .named "Bool" then emit site ["le",home,"1","else",← refusal site]
  else discard <| guardResult site ty {operand := home}

/-- Changing signedness requires a representable mathematical value before
    the target's nominal range can be checked. -/
def convertWord (site : Site) (source target : Ty) (v : Value) : Emit Value := do
  let env := (← read).types
  let domain := env.domain target
  if v.upper ≥ signBit && signed (env.domain source) != signed domain then
    emit site ["le",v.operand,toString (signBit-1),"else",← refusal site]
  guardDomain site domain v

def biased (s : Site) (v : String) : Emit String := do
  let r ← slot
  emit s ["xor",r,v,sign]
  return r

end Vive.Surface.Lowering
