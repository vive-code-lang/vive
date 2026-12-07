-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.Parser.Expression
import Vive.C.Scalar.Header.Tokens
import Vive.C.Scalar.Parser

namespace Vive.C.Storage.Parser
open Scalar (Tokens)
open Scalar.Parser (jump)

/-- A complete copy into a local of the same declared type. The read
    precedes evaluation of the target, including its post-increment. -/
def snapshot (ty : String) (target : Read α) (source : Read β) : Read (α × β) := fun ts => do
  let (value,ts) ← source (← Scalar.Header.consume (ty ++ " item; (memcpy)(&item, &(") ts)
  let (dst,ts) ← target (← Scalar.Header.consume "), sizeof(item));" ts)
  return ((dst,value),← Scalar.Header.consume "= item;" ts)

def action : Read Action
  | .symbol "{" :: tail => do
    let .name name :: _ := tail | none
    let ((dst,src),.symbol "}" :: ts) ← snapshot name expression expression tail | none
    let .index (.cast (.ptr ty false) _) (.bump _ true true) := dst | none
    guard (ty == Ty.named name)
    return (.assign dst src,ts)
  | .name "if" :: .symbol "(" :: ts => do
    let (x,.symbol ")" :: ts) ← expression ts | none
    let (next,ts) ← jump ts
    return (.branch x next,ts)
  | ts => do
    let (x,ts) ← expression ts
    match ts with
    | .symbol ";" :: rest => return (.discard x,rest)
    | .symbol op :: tail =>
      let assign ← match op with
        | "=" => some Action.assign
        | "+=" => some (Action.modify .add)
        | "-=" => some (Action.modify .sub)
        | _ => none
      let (y,.symbol ";" :: tail) ← expression tail | none
      return (assign x y,tail)
    | _ => none

def returned : Read Int
  | .name "return" :: .name "true" :: .symbol ";" :: tail => some (1,tail)
  | .name "return" :: .name "false" :: .symbol ";" :: tail => some (0,tail)
  | .name "return" :: .number 1 :: .symbol ";" :: tail => some (1,tail)
  | .name "return" :: .number 0 :: .symbol ";" :: tail => some (0,tail)
  | .name "return" :: .symbol "-" :: .number 1 :: .symbol ";" :: tail => some (-1,tail)
  | _ => none

private def actions : Nat → Read Block
  | 0,_ => none
  | k+1,ts => do
    if let some (next,ts) := jump ts then return (⟨[],.label next⟩,ts)
    if let some (code,ts) := returned ts then return (⟨[],.result code⟩,ts)
    let (x,rest) ← action ts
    let (b,rest) ← actions k rest
    return ({b with actions := x::b.actions},rest)

def block (ts : Tokens) : Option (Block × Tokens) := actions ts.length ts

end Vive.C.Storage.Parser
