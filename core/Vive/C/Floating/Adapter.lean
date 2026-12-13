-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Adapter.Transfer
import Vive.C.Scalar.Tuple.Parser
import Vive.C.Floating.Worker

/-!
# Public C adapters for mixed IEEE and word workers

A strict public entry first calls the thread-control admission
helper. Its refusal precedes every worker instruction. The ordinary
scalar adapter parser then resolves the staged result, positional
arguments and publication on a true worker return. Its call setup
and result-pointer semantics apply to the mixed worker as well.
The admitted flag represents the result of the runtime helper.
-/

namespace Vive.C.Floating

open Scalar (Tokens Address Store Exit Status)

structure Adapter where
  strict : Bool
  call : Scalar.Adapter
  deriving Repr, DecidableEq

/-- The scalar ABI widens a staged Boolean to a word on publication. -/
def published : Scalar.CType → Scalar.CType
  | .boolean => .u64
  | t => t

abbrev Adapter.destination (a : Adapter) := published a.call.result

def Adapter.finish (a : Adapter) (dst : Nat) (caller : Store) (ret : Status) :=
  a.call.finish dst caller ret a.destination

/-- Consume the IEEE preflight and the refusal appropriate to the
    declared return type before any output object is inspected. -/
def Parser.admission (decl : Option Scalar.Parser.Tuple.ResultType) (name : String) (params : List String) :
    Tokens → Option (Bool × Tokens)
  | .name "if" :: .symbol "(" :: .symbol "!" :: .name "vv_ieee_admitted" ::
      .symbol "(" :: .symbol ")" :: .symbol ")" :: rest => do
    guard (name != "vv_ieee_admitted" && !params.contains "vv_ieee_admitted")
    return (true, ← Scalar.Parser.Tuple.decline decl rest)
  | rest => some (false,rest)

def Parser.parseAdapter (text : String) : Option Adapter := do
  let (name,params,start) ← Scalar.Parser.adapterStart text
  let (strict,body) ← admission none name (params.map (·.name)) start
  return ⟨strict, ← Scalar.Parser.adapterBody name params body published⟩

def Parser.parseTuple (text : String) : Option (Bool × Scalar.TupleAdapter) := do
  let (decl,name,params,ts) ← Scalar.Parser.Tuple.signature text
  let (strict,ts) ← admission decl name (params.map (·.name)) ts
  return (strict, ← Scalar.Parser.Tuple.body decl name params ts)

def Adapter.permits (a : Adapter) (control : Bool) := !a.strict || control

def Adapter.invoke (a : Adapter) (w : Worker) (control : Bool) (platform : Platform) (xs : List Int)
    (dst : Nat) (caller : Store) (fuel : Nat) : Status :=
  if a.permits control then
    match a.call.start w xs caller with
    | .error result => result
    | .ok initial => a.finish dst caller (w.run platform w.address fuel ⟨w.entry, initial⟩)
  else .returned false caller

def runExport (wrapper worker : String) (control : Bool) (platform : Platform) (xs : List Int)
    (dst : Nat) (caller : Store) (fuel : Nat) : Status :=
  match Parser.parseAdapter wrapper, Parser.parseWorker worker with
  | some a, some w => a.invoke w control platform xs dst caller fuel
  | _, _ => .undefined

end Vive.C.Floating
