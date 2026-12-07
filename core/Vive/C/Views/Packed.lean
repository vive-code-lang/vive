-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Packed.Element
import Vive.C.Views.Transfer

/-! The complete packed element assignment with its scoped offset,
    optional value, refusal predicate and control labels. -/
namespace Vive.C.Views
open Scalar (Place Expr Tokens)
open Core (ByteLayout)

structure Packed extends Transfer.Operands where
  layout : ByteLayout
  displacement : Nat
  shift : Nat
  refusal : Option (Expr × String)
  success : String
  deriving DecidableEq, Repr

namespace Packed

private def programs : List (ByteLayout × ByteIO.Program) :=
  ([.u8,.u16le,.u16be,.u24le,.u24be,.u32le,.u32be,.u48le,.u48be,.u64le,.u64be] : List ByteLayout).map
    fun l => (l,ByteIO.layout l)

def identify? (program : ByteIO.Program) : Option ByteLayout :=
  (programs.find? (·.2 == program)).map Prod.fst

private def initializer (ts : Tokens) : Option (Expr × Tokens) := do
  let (e,.symbol ";" :: rest) ← Scalar.Parser.expression scope ts | none
  return (e,rest)

private def source? : Tokens → Option (Option Expr × Tokens)
  | .name "const" :: .name "uint64_t" :: .name "value" :: .symbol "=" :: ts => do
    let (e,rest) ← initializer ts
    return (some e,rest)
  | ts => some (none,ts)

private def preamble : Tokens → Option (Option (Expr × String) × Tokens)
  | .name "if" :: .symbol "(" :: ts => do
    let (.branch cond_ fail,rest) ← Scalar.Parser.branch scope ts | none
    return (some (cond_,fail),rest)
  | ts => some (none,ts)

private def target (ts : Tokens) : Option (Place × Nat × Tokens) := do
  let (.outer out,.symbol "=" :: rest) ← Scalar.Parser.object scope ts | none
  let (rhs,rest) ← initializer rest
  match rhs with
  | .load (.temp 1) => return (out,0,rest)
  | .binary .shl (.load (.temp 1)) (.literal _ (.ofNat k)) => do
    guard (k < 64)
    return (out,k,rest)
  | _ => none

def parseFrom (slice : Bool) : Tokens → Option (Packed × Tokens)
  | .symbol "{" :: .name "const" :: .name "uint64_t" :: .name "offset" :: .symbol "=" :: ts => do
    let (index,ts) ← initializer ts
    let (source,ts) ← source? ts
    let (refusal,ts) ← preamble ts
    let (address,program,ts) ← elementFrom slice source.isSome ts
    let layout ← identify? program
    let (action,shift,ts) ← match source with
      | some src => pure (Transfer.Action.store src,0,ts)
      | none => do
        let (dst,k,rest) ← target ts
        pure (Transfer.Action.load dst,k,rest)
    let (success,.symbol "}" :: tail) ← Scalar.Parser.jump ts | none
    return (⟨⟨address.view,index,action⟩,layout,address.displacement,shift,refusal,success⟩,tail)
  | _ => none

def parse (ts : Tokens) := parseFrom false ts

abbrev outside (len : Expr) (bytes : Nat) : Expr :=
  let width := Expr.literal .int bytes
  .orElse (.binary .lt len width) (.binary .gt (.load (.temp 0)) (.binary .sub len width))

end Packed
end Vive.C.Views
