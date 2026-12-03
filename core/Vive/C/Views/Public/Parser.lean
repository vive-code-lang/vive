-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Public.Signature
import Vive.C.Views.Public.Guards

/-! Parse a complete public byte-view wrapper, binding the actual pointer
    and size to their descriptor, the descriptor to its worker position
    and each output local to the corresponding result. -/
namespace Vive.C.Views

structure Mode where
  kind : Kind
  pointer : Bool
  deriving Repr, DecidableEq

namespace Public
open Scalar (Tokens)

structure Wrapper where
  name : String
  target : String
  inputs : List Mode
  outputs : List String
  resultType : Option String
  tests : List Test
  deriving Repr, DecidableEq

def Wrapper.byValue (w : Wrapper) := w.resultType.isSome
def Wrapper.regions (w : Wrapper) := Views.regions (w.inputs.map Mode.kind) (if w.byValue then 0 else w.outputs.length)
def Wrapper.modes (w : Wrapper) := w.inputs ++ List.replicate w.outputs.length ⟨.word,true⟩

namespace Parser

private def locals : List Input → Tokens → Option (List String × List String × Tokens)
  | [],ts => some ([],[],ts)
  | .scalar name::is,ts => do
    let (names,descriptors,tail) ← locals is ts
    return (name::names,descriptors,tail)
  | .view edit ptr count::is,
    .name ty :: .name id :: .symbol "=" :: .symbol "{" :: .name p :: .symbol "," ::
    .name n :: .symbol "}" :: .symbol ";" :: rest => do
    guard (ty == descriptor edit && Scalar.Lexer.identifier id && p == ptr && n == count)
    let (names,descriptors,tail) ← locals is rest
    return (id::names,id::descriptors,tail)
  | _,_ => none

private def reserved := Guards.helpers ++ ["vv_bytes","vv_mutbytes","vv_addr_range","uint64_t","uint8_t","size_t"]

private def caller (ts : Tokens) : Option (List Scalar.Variable × String × List Scalar.Actual × Tokens) := do
  let (out,.name "if" :: .symbol "(" :: .symbol "!" :: tail) := Scalar.Parser.localDecls ts | none
  let (target,actual,.symbol ")" :: rest) ← Scalar.Parser.callHead tail | none
  return (out,target,actual,rest)

private def matchesArgs (inputs tmp : List String) (actual : List Scalar.Actual) :=
  actual.map Scalar.Actual.place == (inputs ++ tmp).map Scalar.Place.name &&
    (actual.drop inputs.length).all Scalar.Actual.pointer

private def distinct (sig : Signature) (target : String) (descriptors tmp cached : List String) :=
  let args := sig.inputs.flatMap Input.names
  let ptr := if sig.result.isSome then [] else sig.outputs.map Scalar.Variable.name
  decide ((sig.name :: target :: args ++ ptr ++ descriptors ++ tmp ++ cached ++ reserved).Nodup)

def parse (text : String) : Option Wrapper := do
  let (sig,ts) ← declaration text
  let decline := Scalar.Parser.Tuple.decline sig.result
  let (cached,tests,ts) := Guards.parse (extent sig) decline ts
  let (inputs,descriptors,ts) ← locals sig.inputs ts
  let (out,target,actual,ts) ← caller ts
  guard (out.length == sig.outputs.length && out.all (·.ty == .u64))
  let outputs := sig.outputs.map Scalar.Variable.name
  let tmp := out.map Scalar.Variable.name
  guard (distinct sig target descriptors tmp cached)
  guard (matchesArgs inputs tmp actual)
  guard (Scalar.Parser.Tuple.publication sig.result sig.outputs out (← decline ts))
  let modes := (sig.inputs.map Input.kind).zipWith Mode.mk (actual.map Scalar.Actual.pointer)
  return ⟨sig.name,target,modes,outputs,sig.result.map (·.tag),tests⟩

end Parser
end Public
end Vive.C.Views
