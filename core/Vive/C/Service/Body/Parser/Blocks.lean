-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Parser.Allocation
import Vive.C.Service.Body.Parser.Calls
import Vive.C.Service.Body.Parser.Bytes
import Vive.C.Mapped.Owners.Parser
import Vive.C.Scalar.Function
import Vive.C.Storage.Parser.Block
import Vive.C.Storage.ExpressionType
import Vive.C.Floating.Parser

/-! Parse the effects and final transfer of one labeled service block. -/
namespace Vive.C.Service.Body.Parser
open Mapped.Body (Variable Vars)
open Scalar (Tokens Token)
open Scalar.Parser (Declarations)

def last (vs : Vars) (ts : Tokens) : Option (Last × Tokens) := do
  if let some (code,ts) := Storage.Parser.returned ts then return (.ret code,ts)
  if let some k := predicate vs ts then return k
  if let some k := invocation vs ts then return k
  if let some k := copyCells vs ts then return k
  if let some k := allocate vs ts then return k
  if let some k := byteAccess vs ts then return k
  if vs.any (·.ty == .owner) then
    if let some (op,rest) := Mapped.Owners.Parser.operation vs ts then return (.access op,rest)
  let storage := Storage.Parser.block ts
  if let some (op,t) := storage then
    if !op.calls (fun name => (Storage.scalarResult? name).isNone) then return (.structured op,t)
  -- Bitcasts and scalar intrinsics such as the wide product have their
  -- own expression grammars. Collection calls remain storage effects.
  if let some (f,t) := Floating.Parser.fragment ts then
    if f.rhs matches .bits .. then return (.floating f,t)
  if let some (f,t) := Scalar.Parser.fragment ts then return (.raw f,t)
  let (op,t) ← storage
  return (.structured op,t)

def block (vs : Vars) (ts : Tokens) : Option (Block × Tokens) := do
  let (pre,ts) := Scalar.TokenReader.many (effect vs) ts
  let (term,ts) ← last vs ts
  if term matches .test (.send true _) .. | .test (.receive true _) .. | .test .acquire .. then guard pre.isEmpty
  return (⟨pre,term⟩,ts)

end Vive.C.Service.Body.Parser
