-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Staged
import Vive.C.Objects.Public.Parser
import Vive.C.Views.Public.Signature

namespace Vive.C.Views.Snapshots
open Objects.Public (Formal)
open Mapped.Body.Public (Aliases)

structure Adapter where
  name : String
  target : String
  inputs : List Mode
  alias : String
  bounds : List (Nat × Objects.Test)
  tests : List Test
  status : Scalar.StatusTest
  deriving Repr,DecidableEq

private def parameter (ds : Aliases) : Scalar.TokenReader (Sum Formal Mapped.Body.Public.Formal) := fun ts => do
  if let .name ty :: .symbol "*" :: .name ptr :: tail := ts then
    if let some alias := ds.lookup ty then
      guard (Scalar.Lexer.identifier ptr)
      return (.inr ⟨ptr,ty,some alias,true⟩,tail)
  let (p,tail) ← Objects.Public.Parser.parameter [] ts
  return (.inl p,tail)

private def extent (args : List Formal) (out : String) : Guards.Extent := fun ts => do
  if let .name ptr :: .symbol "," :: .name "sizeof" :: .symbol "*" :: .name ty :: tail := ts then
    guard (ptr == out && ty == out)
    return (.view args.length true,tail)
  Objects.Public.Parser.extent args ts

def parse (text : String) : Option Adapter := do
  let (ds,text) ← Mapped.Body.Public.declarations (text.splitOn "\n")
  guard ((ds.map Prod.fst).Nodup)
  let (none,name,params,ts) ← Scalar.Parser.Tuple.functionWith (parameter ds) text | none
  let .inr out :: rest := params.reverse | none
  let args ← rest.reverse.mapM (fun p => match p with | .inl x => some x | _ => none)
  let kinds ← inputKinds args
  let bounds := Objects.Public.Parser.bound args
  let (prior,ts) := Scalar.Parser.refusals bounds ts
  let (ids,tests,ts) := Guards.parse (extent args out.name) (Scalar.Parser.Tuple.decline none) ts
  let (checks,ts) := Scalar.Parser.refusals bounds ts
  let (operands,_,[],ts) ← Objects.Public.Parser.locals 0 args ts | none
  let spans := args.filter (·.extent.isSome)
  let reserved := ids ++ spans.flatMap Formal.names ++ Objects.Public.Parser.reserved ++ ds.map Prod.fst
  let (target,pointers,.snapshot alias,status) ← Read.complete (Mapped.Body.Public.publish name reserved operands out) ts | none
  return ⟨name,target,kinds.zipWith Mode.mk pointers,alias,prior ++ checks,tests,status⟩
end Vive.C.Views.Snapshots
