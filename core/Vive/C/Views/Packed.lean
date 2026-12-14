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

private def initializer : Read Expr := Scalar.Parser.expression scope <* Read.skip ";"

private def target : Read (Transfer.Action × Nat) := do
  let .outer out ← Scalar.Parser.object scope | failure
  match ← Read.after "=" initializer with
  | .load (.temp 1) => return (.load out,0)
  | .binary .shl (.load (.temp 1)) (.literal _ (.ofNat k)) =>
    guard (k < 64)
    return (.load out,k)
  | _ => failure

def parseFrom (slice : Bool) : Read Packed := do
  let index ← Read.after "{const uint64_t offset =" initializer
  let source ← optional (Read.after "const uint64_t value =" initializer)
  let refusal ← optional do
    let .branch cond_ fail ← Read.after "if (" (Scalar.Parser.branch scope) | failure
    return (cond_,fail)
  let (address,program) ← element slice source.isSome
  let some layout := identify? program | failure
  let (action,shift) ← match source with
    | some src => pure (Transfer.Action.store src,0)
    | none => target
  let success ← Scalar.Parser.jump
  Read.skip "}"
  return ⟨⟨address.view,index,action⟩,layout,address.displacement,shift,refusal,success⟩

def parse (ts : Tokens) := parseFrom false ts

abbrev outside (len : Expr) (bytes : Nat) : Expr :=
  let width := Expr.literal .int bytes
  .orElse (.binary .lt len width) (.binary .gt (.load (.temp 0)) (.binary .sub len width))

end Packed
end Vive.C.Views
