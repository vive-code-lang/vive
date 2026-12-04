-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Vectors.Transfers
import Vive.C.Destructors

/-! Read a request in word units, capacity projection or destructor call
on the vector lvalue of a declared worker variable. -/
namespace Vive.C.Mapped.Vectors.Parser

open Body (Vars)
open Body.Parser (part place operand)
open Scalar (Tokens)
open Scalar.Header (consume)
open Scalar.Parser (jump)

private def request (vs : Vars) (ts : Tokens) : Option (Operation × Tokens) := do
  let .name "if" :: .symbol "(" :: .name helper :: ts := ts | none
  let ctor ← match helper with
    | "vv_buffer_init" => some Operation.init
    | "vv_buffer_shrink_to" => some Operation.shrink
    | "vv_buffer_reserve" => some Operation.reserve
    | _ => none
  let ts ← consume "(&" ts
  let (p,.symbol "," :: ts) ← place ts | none
  let (x,ts) ← Scalar.Parser.expression {} ts
  let ts ← consume ", sizeof(uint64_t)))" ts
  let (y,ts) ← jump ts
  let (n,ts) ← jump ts
  return (ctor (← vs.id? p) (← operand vs x) y n,ts)

private def capacity (vs : Vars) (ts : Tokens) : Option (Operation × Tokens) := do
  let (p,.symbol "=" :: ts) ← place ts | none
  let (b,.symbol ";" :: ts) ← part vs "cap" ts | none
  let (next,ts) ← jump ts
  return (.capacity (← vs.id? p) b next,ts)

private def drop (vs : Vars) (ts : Tokens) : Option (Operation × Tokens) := do
  let (call,ts) ← Destructors.call ts
  let (next,ts) ← jump ts
  let p := if call.arg.pointer then call.arg.place else .deref call.arg.place
  return (.drop (← vs.id? p) call.target next,ts)

def operation (vs : Vars) (ts : Tokens) (storage : Body.CType := .object "vv_buffer") :=
  (request vs ts <|> capacity vs ts <|> transfer vs ts <|> drop vs ts).filter
    (fun (op,_) => vs.type? op.vector == some storage)

end Vive.C.Mapped.Vectors.Parser
