-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Public.Signature
import Vive.C.Views.Public.Guards

namespace Vive.C.Objects.Public
open Scalar (Tokens)
open Declarations (Registry)
open Views (Test)

/-- An entire exporting definition. Slot order follows its C ABI
    with a pointer/count pair collapsed to its local descriptor.
    Each scalar result has a staged worker local. -/
structure Wrapper where
  name : String
  target : String
  parameters : List Shape
  pointers : List Bool
  geometry : List Nat
  tests : List Views.Test
  status : Scalar.StatusTest
  deriving Repr, DecidableEq

namespace Parser

/-- Read both the scaling limit and conditional address alignment.
    Every operand identifies the same pointer/count parameter. -/
private def aligned (args : List Formal) : Tokens → Option (Nat × Tokens)
  | .name "if" :: .symbol "(" :: .name len :: .symbol ">" :: .name "SIZE_MAX" ::
    .symbol "/" :: .name "sizeof" :: .symbol "*" :: .name name :: .symbol "||" ::
    .symbol "(" :: .name amount :: .symbol "&&" :: .symbol "(" :: .name "uintptr_t" ::
    .symbol ")" :: .name ptr :: .symbol "%" :: .name "alignof" :: .symbol "(" ::
    .name ty :: .symbol ")" :: .symbol ")" :: .symbol ")" :: ts => do
    guard (name == ptr && len == amount)
    let i ← (args.map Formal.name).idxOf? name
    let arg ← args[i]?
    let .span _ elem .. := arg.shape | none
    guard (arg.extent == some len && elem == ty)
    return (i,← Scalar.Parser.Tuple.decline none ts)
  | _ => none

private def guards (args : List Formal) : Nat → Views.Guards.Cache → Tokens →
    List String × List Nat × List Views.Test × Tokens
  | 0,cache,ts => (cache.map Prod.fst,[],[],ts)
  | n+1,cache,ts =>
    match aligned args ts with
    | some (idx,tail) =>
      let (ids,measured,tests,end_) := guards args n cache tail
      (ids,idx::measured,tests,end_)
    | none =>
      match Views.Guards.next (extent args) (Scalar.Parser.Tuple.decline none) cache ts with
      | none => (cache.map Prod.fst,[],[],ts)
      | some (more,range,tail) =>
        let (ids,measured,tests,end_) := guards args n more tail
        (ids,measured,range ++ tests,end_)

private def cast (edit : Bool) (elem : String) : Tokens → Option Tokens
  | .symbol "(" :: .name "uint8_t" :: .symbol "*" :: .symbol ")" :: tail => if edit then some tail else none
  | .symbol "(" :: .name "const" :: .name "uint8_t" :: .symbol "*" :: .symbol ")" :: tail => if edit then none else some tail
  | ts => if elem == "uint8_t" then some ts else none

private def locals (i : Nat) : List Formal → Tokens → Option (List String × List String × List Nat × Tokens)
  | [],ts => some ([],[],[],ts)
  | ⟨.number _,name,_⟩::more,ts => do
    let (operands,defs,slices,tail) ← locals (i+1) more ts
    return (name::operands,defs,slices,tail)
  | ⟨.span edit elem ..,ptr,some len⟩::more,
      .name kind :: .name id :: .symbol "=" :: .symbol "{" :: ts => do
    let slice := kind == "vv_slice" && !edit
    guard (slice || kind == (if edit then "vv_mutbytes" else "vv_bytes"))
    let tail ← if slice then some ts else cast edit elem ts
    let .name p :: .symbol "," :: .name n :: .symbol "}" :: .symbol ";" :: rest := tail | none
    guard (Scalar.Lexer.identifier id && p == ptr && n == len)
    let (operands,defs,slices,tail) ← locals (i+1) more rest
    return (id::operands,id::defs,if slice then i::slices else slices,tail)
  | _,_ => none

private def reserved := Views.Guards.helpers ++ ["vv_bytes","vv_mutbytes","vv_addr_range","uint8_t","size_t","uintptr_t","SIZE_MAX","alignof"]

def describe (reg : Registry) (text : String) : Option (Wrapper × List Nat) := do
  let (name,params,ts) ← signature reg text
  let (args,outs) := params.span (!·.shape.output)
  let outputs ← outs.mapM Formal.result?
  let (ids,shape,tests,tail) := guards params ts.length [] ts
  let (operands,defs,slices,ts) ← locals 0 args tail
  let (call,end_) ← Scalar.Parser.Tuple.caller ts
  let temps := call.staged
  let names := [name,call.target] ++ params.flatMap Formal.names ++ defs ++ ids ++ temps.map Scalar.Variable.name
  guard (decide (names ++ reserved).Nodup && (slices.isEmpty || !names.contains "vv_slice"))
  guard (temps.map Scalar.Variable.ty == outputs.map Scalar.Variable.ty && call.supplied operands)
  guard (Scalar.Parser.Tuple.publication none outputs temps (← Scalar.Parser.Tuple.decline none end_))
  return (⟨name,call.target,params.map Formal.shape,call.actuals.map Scalar.Actual.pointer,shape,tests,call.status⟩,slices)

def parse (reg : Registry) (text : String) : Option Wrapper := do
  let (wrapper,[]) ← describe reg text | none
  return wrapper

end Parser

def wrapper (u : C.TranslationUnit) (name : String) : Option Wrapper := do
  let w ← Parser.parse (Declarations.registry u.declarations) (← u.definitions.getLast?)
  guard (w.name == name)
  return w

end Vive.C.Objects.Public
