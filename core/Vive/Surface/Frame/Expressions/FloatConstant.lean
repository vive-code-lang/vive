-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE
import Vive.IEEE.Decimal
import Vive.Surface.Frame.Parser

/-! Round each step of a closed expression at the destination precision. -/
namespace Vive.Surface.Frame.Expressions

def intrinsicAvailable (t : Token) : Compile Bool := do
  if t.isIntrinsic then return true
  let s ← get
  return !(← hasCall t.text) && (s.shapes.lookup? (s.calls.nominals.resolve t.text)).isNone

def staticFloat (t : Token) : Compile Bool := do
  unless t.text == "static" do return false
  unless (← callAt t) == "static" do return false
  intrinsicAvailable t

def floatIntrinsic? (t : Token) : Compile (Option Source.FloatIntrinsic) := do
  let some op := Source.FloatIntrinsic.ofName? t.text | return none
  return if ← intrinsicAvailable t then some op else none

def contextualFloat : Expr → Compile Bool :=
  floatContext staticFloat fun t => do
    return (← floatIntrinsic? {t with text := ← callAt t}).isSome

private def constantBits (p : IEEE.Precision) (e : Expr) : Compile (IEEE.Raw p) := do
  match e with
  | .name t | .literal t _ =>
    if t.isBase10 then return IEEE.ofDecimal p t.text
  | .unary t x =>
    if t.text == "-" then return IEEE.negate p (← constantBits p x)
  | .binary t x y =>
    if let some op := IEEE.Binary.ofSymbol? t.text then
      return op.apply p (← constantBits p x) (← constantBits p y)
  | .call t ⟨args⟩ =>
    match ← floatIntrinsic? {t with text := ← callAt t}, args with
    | some .sqrt, [x] => return IEEE.sqrt p (← constantBits p x)
    | some .fma, [x,y,z] => return IEEE.fma p (← constantBits p x) (← constantBits p y) (← constantBits p z)
    | _,_ => pure ()
  | _ => pure ()
  problem (e.site.token "") "static expects decimal literals, +, -, *, /, sqrt(x) or fma(a, b, c)"

def floatConstant (t : Token) (e : Expr) (dest : Option String) : Compile String := do
  let out ← match dest with | some x => pure x | none => freshSlot "f64"
  let some precisions := (← placeType out).bind (← get).shapes.floatPrecisions?
    | problem t "decimal literal requires f32 or f64"
  let values ← precisions.mapM fun p => do return toString (← constantBits p e).toNat
  emit t.toSite ("fp.from_bits" :: out :: values)
  return out

end Vive.Surface.Frame.Expressions
