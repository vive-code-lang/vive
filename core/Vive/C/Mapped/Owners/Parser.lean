-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Parser.Expressions

/-! Read allocate/drop calls, subscripts and their optional explicit
bounds guards. The typed owner lvalue resolves through the original
function declaration. -/
namespace Vive.C.Mapped.Owners.Parser

open Body (Vars)
open Body.Parser (slot operand word)
open Read
open Core.IR (Arg)

private def flavor : String → Option Flavor
  | "vv_owner_new" => some .zeroed
  | "vv_owner_overwrite" => some .overwrite
  | _ => none

private def index (vs : Vars) (obj : Scalar.Place) : Read (Nat × Arg) := do
  let .field p "data" := obj | failure
  let i ← liftM (vs.id? p)
  guard (vs.type? i == some .owner)
  skip "["
  if let some n ← optional (Vive.C.Owners.Allocation.offset <* skip "]") then
    return (i,.lit (n.eval (2^64-1)).toUInt64)
  return (i,← word vs <* skip "]")

private def bounds (vs : Vars) : Read (Option (Nat × Arg × String)) := do
  unless ← accept "if (" do return none
  let (idx,size) ← match ← Scalar.Parser.expression {} with
    | .unary .logicalNot (.binary .lt x y) | .binary .ge x y => pure (x,y)
    | _ => failure
  let .load (.outer (.field p "len")) := size | failure
  let i ← liftM (vs.id? p)
  let x ← liftM (operand vs idx)
  return some (i,x,← target ")")

private def destination (v : Nat) (x : Arg) (check_ : Option (Nat × Arg × String)) : Option (Option String) :=
  match check_ with
  | none => some none
  | some (w,y,fail) => if v == w && x == y then some (some fail) else none

private def initial (vs : Vars) : Read (List Arg) := do
  if ← accept "NULL" then return []
  after "(const uint64_t[]){" (Scalar.TokenReader.commaList "}" (word vs))

private def cleared (vs : Vars) (dest : String) : Read Operation := do
  let idx ← liftM (vs.id? (.name dest))
  let b ← Vive.C.Owners.Allocation.parsePrefix dest ""
  return .allocate ⟨.overwrite,b.stores⟩ idx (.lit b.words.toUInt64) b.granted b.refused

private def construct (vs : Vars) (fn : String) : Read Operation := do
  let v ← slot vs
  if fn == "vv_owner_from" then
    let xs ← after "," (initial vs)
    let n ← after "," number
    guard (n = xs.length ∧ n < 2^63)
    return .fromWords v xs (← target "))") (← Scalar.Parser.jump)
  let some kind := flavor fn | failure
  let n ← after "," (word vs)
  return .allocate {flavor := kind} v n (← target "))") (← Scalar.Parser.jump)

private def access (vs : Vars) : Read Operation := do
  let test ← bounds vs
  let lhs ← object
  if lhs matches .field .. then
    let (v,i) ← index vs lhs
    let x ← after "=" (word vs)
    let no ← liftM (destination v i test)
    return .store v i x (← target ";") no
  let d ← liftM (vs.id? lhs)
  let (v,i) ← index vs (← after "=" object)
  let no ← liftM (destination v i test)
  return .load d v i (← target ";") no

def operation (vs : Vars) : Read Operation
  | ts@(.name "if" :: .symbol "(" :: .symbol "!" :: .symbol "(" :: .name "vv_owner_overwrite" ::
      .symbol "(" :: .symbol "&" :: .name dest :: _) => cleared vs dest ts
  | .name "if" :: .symbol "(" :: .name fn :: .symbol "(" :: .symbol "&" :: args => construct vs fn args
  | .name "vv_owner_drop" :: .symbol "(" :: .symbol "&" :: args =>
    (Operation.drop <$> slot vs <*> target ");") args
  | ts => access vs ts

end Vive.C.Mapped.Owners.Parser
