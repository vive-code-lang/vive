-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Vectors.Exchange
import Vive.C.Destructors

/-! Read a request in word units, capacity projection or destructor call
on the vector lvalue of a declared worker variable. -/
namespace Vive.C.Mapped.Vectors.Parser

open Body (Vars)
open Body.Parser (part place operand)
open Scalar (Tokens)
open Scalar.Header (consume)
open Scalar.Parser (jump)

private abbrev Branch := String → String → Operation

private def word (vs : Vars) (ts : Tokens) : Option (Vive.Core.IR.Arg × Tokens) := do
  let .symbol "," :: ts := ts | none
  let (x,ts) ← Scalar.Parser.expression {} ts
  return (← operand vs x,ts)

private def method (vs : Vars) (dst : Nat) (x : Vive.Core.IR.Arg) (ts : Tokens) : String → Option (Branch × Tokens)
  | "vv_buffer_init" => some (Operation.init dst x,ts)
  | "vv_buffer_shrink_to" => some (Operation.shrink dst x,ts)
  | "vv_buffer_reserve" => some (Operation.reserve dst x,ts)
  | "vv_buffer_extend_within" => do
    let (stop,ts) ← word vs ts
    return (Operation.within dst ⟨x,stop,none⟩,ts)
  | "vv_buffer_copy_within" => do
    let (stop,ts) ← word vs ts
    let (dest,ts) ← word vs ts
    return (Operation.within dst ⟨x,stop,some dest⟩,ts)
  | _ => none

private def request (item : String) (vs : Vars) (ts : Tokens) : Option (Operation × Tokens) := do
  let .name "if" :: .symbol "(" :: .name helper :: ts := ts | none
  guard (helper.startsWith "vv_buffer_")
  let (p,ts) ← place (← consume "(&" ts)
  let (x,ts) ← word vs ts
  let (ctor,ts) ← method vs (← vs.id? p) x ts helper
  let ts ← consume (", sizeof(" ++ item ++ ")))") ts
  let (y,ts) ← jump ts
  let (n,ts) ← jump ts
  return (ctor y n,ts)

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

def operation (vs : Vars) (ts : Tokens) (storage : Body.CType := .object "vv_buffer") (item : String := "uint64_t") :=
  (request item vs ts <|> capacity vs ts <|> exchange vs ts <|> transfer vs ts item <|> drop vs ts).filter
    (fun (op,_) => vs.type? op.vector == some storage)

end Vive.C.Mapped.Vectors.Parser
