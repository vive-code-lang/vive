-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Allocation
import Vive.C.Service.Body.Parser.Calls
import Vive.C.Service.Body.Parser.Bytes
import Vive.C.Service.Parser
import Vive.C.Scalar.Worker
import Vive.C.Storage.Parser.Block

/-! Parse the effects and final transfer of one labeled service block. -/
namespace Vive.C.Service.Body.Parser
open Mapped.Body (Variable Vars)
open Scalar (Tokens Token)
open Scalar.Parser (Declarations)

private def ret : Parse Last
  | .name "return" :: .name "true" :: .symbol ";" :: tail => some (.ret 1,tail)
  | .name "return" :: .name "false" :: .symbol ";" :: tail => some (.ret 0,tail)
  | .name "return" :: .number 1 :: .symbol ";" :: tail => some (.ret 1,tail)
  | .name "return" :: .number 0 :: .symbol ";" :: tail => some (.ret 0,tail)
  | .name "return" :: .symbol "-" :: .number 1 :: .symbol ";" :: tail => some (.ret (-1),tail)
  | _ => none

def last (vs : Vars) (ts : Tokens) : Option (Last × Tokens) := do
  if let some k := ret ts then return k
  if let some k := predicate vs ts then return k
  if let some k := invocation vs ts then return k
  if let some k := copyCells vs ts then return k
  if let some k := allocate vs ts then return k
  if let some k := byteAccess vs ts then return k
  if vs.any (·.ty == .owner) then
    if let some (op,rest) := Mapped.Owners.Parser.operation vs ts then return (.access op,rest)
  let plain := fun () => (Scalar.Parser.fragment ts).map (fun (f,t) => (Last.raw f,t))
  let typed := fun () => (Storage.Parser.block ts).map (fun (b,t) => (Last.structured b,t))
  if vs.any (·.ty matches .object _ | .sequence | .flag) then typed () <|> plain () else plain () <|> typed ()

private def effects (vs : Vars) : Nat → Tokens → List Prefix × Tokens
  | 0,ts => ([],ts)
  | k+1,ts =>
    if let some (a,next) := effect vs ts then
      let (more,rest) := effects vs k next
      (a::more,rest)
    else ([],ts)

def block (vs : Vars) (ts : Tokens) : Option (Block × Tokens) := do
  let (pre,ts) := effects vs ts.length ts
  let (term,ts) ← last vs ts
  if term matches .test (.send true _) .. | .test (.receive true _) .. | .test .acquire .. then guard pre.isEmpty
  return (⟨pre,term⟩,ts)

end Vive.C.Service.Body.Parser
