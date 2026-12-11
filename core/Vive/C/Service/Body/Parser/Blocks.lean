-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Allocation
import Vive.C.Service.Body.Parser.Calls
import Vive.C.Service.Body.Parser.Bytes
import Vive.C.Mapped.Owners.Parser
import Vive.C.Scalar.Function
import Vive.C.Storage.Parser.Block
import Vive.C.Floating.Parser

/-! Parse the effects and final transfer of one labeled service block. -/
namespace Vive.C.Service.Body.Parser
open Mapped.Body (Variable Vars)
open Scalar (Tokens Token)
open Scalar.Parser (Declarations)

def last (vs : Vars) (ts : Tokens) (rich : Bool := false) : Option (Last × Tokens) := do
  if let some (code,ts) := Storage.Parser.returned ts then return (.ret code,ts)
  if let some k := predicate vs ts then return k
  if let some k := invocation vs ts then return k
  if let some k := copyCells vs ts then return k
  if let some k := allocate vs ts then return k
  if let some k := byteAccess vs ts then return k
  if vs.any (·.ty == .owner) then
    if let some (op,rest) := Mapped.Owners.Parser.operation vs ts then return (.access op,rest)
  let plain := fun () => (Scalar.Parser.fragment ts).map (fun (f,t) => (Last.raw f,t))
  let ieee := fun () => do
    let (f,t) ← Floating.Parser.fragment ts
    guard (f.rhs matches .bits ..)
    some (Last.floating f,t)
  let typed := fun () => (Storage.Parser.block ts).map (fun (b,t) => (Last.structured b,t))
  if rich || vs.any (·.ty matches .object _ | .sequence | .flag) then ieee () <|> typed () <|> plain () else plain () <|> ieee () <|> typed ()

def block (vs : Vars) (ts : Tokens) (rich : Bool := false) : Option (Block × Tokens) := do
  let (pre,ts) := Scalar.TokenReader.many (effect vs) ts
  let (term,ts) ← last vs ts rich
  if term matches .test (.send true _) .. | .test (.receive true _) .. | .test .acquire .. then guard pre.isEmpty
  return (⟨pre,term⟩,ts)

end Vive.C.Service.Body.Parser
