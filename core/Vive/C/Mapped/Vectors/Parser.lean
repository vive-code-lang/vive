-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Vectors.Exchange
import Vive.C.Destructors

/-! Read a request in word units, capacity projection or destructor call
on the vector lvalue of a declared worker variable. -/
namespace Vive.C.Mapped.Vectors.Parser

open Body (Vars)
open Body.Parser (part place operand)
open Scalar (Tokens)
open Read (after target)
open Scalar.Parser (jump)

private abbrev Branch := String → String → Operation

private def word (vs : Vars) : Read Vive.Core.IR.Arg := do
  liftM (operand vs (← Read.arg ","))

private def method (vs : Vars) (dst : Nat) (x : Vive.Core.IR.Arg) : String → Read Branch
  | "vv_buffer_init" => pure (Operation.init dst x)
  | "vv_buffer_shrink_to" => pure (Operation.shrink dst x)
  | "vv_buffer_reserve" => pure (Operation.reserve dst x)
  | "vv_buffer_extend_within" => do return Operation.within dst ⟨x,← word vs,none⟩
  | "vv_buffer_copy_within" => do return Operation.within dst ⟨x,← word vs,some (← word vs)⟩
  | _ => failure

private def request (item : String) (vs : Vars) : Read Operation := do
  let helper ← after "if (" Read.named
  guard (helper.startsWith "vv_buffer_")
  let p ← after "(&" place
  let ctor ← method vs (← liftM (vs.id? p)) (← word vs) helper
  return ctor (← target (", sizeof(" ++ item ++ ")))")) (← jump)

private def capacity (vs : Vars) : Read Operation := do
  let p ← place
  let b ← after "=" (part vs "cap")
  return .capacity (← liftM (vs.id? p)) b (← target ";")

private def drop (vs : Vars) : Read Operation := do
  let call ← Destructors.call
  let p := if call.arg.pointer then call.arg.place else .deref call.arg.place
  return .drop (← liftM (vs.id? p)) call.target (← jump)

private def mutation (item : String) (vs : Vars) : Read Operation := do
  unless ← Read.accept "if (" do return ← transfer item vs none
  let .unary .logicalNot cond ← Scalar.Parser.expression {} | failure
  let no ← target ")"
  exchange vs cond no <|> transfer item vs (some (cond,no))

def operation (vs : Vars) (ts : Tokens) (storage : Body.CType := .object "vv_buffer") (item : String := "uint64_t") :=
  (request item vs ts <|> capacity vs ts <|> mutation item vs ts <|> drop vs ts).filter
    (fun (op,_) => vs.type? op.vector == some storage)

end Vive.C.Mapped.Vectors.Parser
