-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Public.Signature
import Vive.C.Objects.Operands
import Vive.C.Views.Public.Grouped
import Vive.C.Scalar.Tuple.Parser

namespace Vive.C.Objects.Public
open Scalar (Tokens)
open Declarations (Registry)

/-- An entire exporting definition. Slot order follows its C ABI
    with a pointer/count pair collapsed to its local descriptor.
    Each scalar result has a staged worker local. -/
structure Wrapper where
  name : String
  target : String
  parameters : List Shape
  pointers : List Bool
  slices : List Nat
  geometry : List Nat
  tests : List Views.Test
  status : Scalar.StatusTest
  /-- Slots staged as C Booleans and published as unsigned words. -/
  flags : List Nat
  grouped : Option Views.Grouped
  bounds : List (Nat × Test)
  deriving Repr, DecidableEq

namespace Parser

/-- A scaled guard is both a geometry check and a range opening. Read
    the count, sizeof operand and alignment from the same C parameter. -/
private def elements (args : List Formal) : Views.Guards.Extent
  | .name ptr :: .symbol "," :: .name count :: .symbol "," :: .name "sizeof" :: .symbol "*" ::
    .name data :: .symbol "," :: .name "alignof" :: .symbol "(" :: .name ty :: .symbol ")" :: rest => do
    let i ← args.findIdx? (·.name == ptr)
    let arg ← args[i]?
    let .span edit elem .. := arg.shape | none
    guard (data == ptr && arg.extent == some count && elem == ty)
    return (.view i edit,rest)
  | _ => none

private def cast (edit : Bool) (elem : String) : Tokens → Option Tokens
  | .symbol "(" :: .name "uint8_t" :: .symbol "*" :: .symbol ")" :: tail => if edit then some tail else none
  | .symbol "(" :: .name "const" :: .name "uint8_t" :: .symbol "*" :: .symbol ")" :: tail => if edit then none else some tail
  | ts => if elem == "uint8_t" then some ts else none

private def descriptor (edit : Bool) (elem ptr len : String) : Read (String × Bool) := fun ts => do
  let .name kind :: .name id :: .symbol "=" :: .symbol "{" :: ts := ts | none
  let slice := kind == "vv_slice"
  let ts ← if slice then some ts else cast edit elem ts
  let .name p :: .symbol "," :: .name n :: .symbol "}" :: .symbol ";" :: ts := ts | none
  guard (if edit then kind == "vv_mutbytes" else kind == "vv_bytes" || slice)
  guard (Scalar.Lexer.identifier id && p == ptr && n == len)
  return ((id,slice),ts)

private def readLocals (i : Nat) (operands defs : List String) (slices : List Nat) :
    List Formal → Tokens → Option (List String × List String × List Nat × Tokens)
  | [],ts => some (operands.reverse,defs.reverse,slices.reverse,ts)
  | ⟨.reference ..,name,none⟩::more,ts
  | ⟨.number _,name,_⟩::more,ts => readLocals (i+1) (name::operands) defs slices more ts
  | ⟨.span edit elem ..,ptr,some len⟩::more,ts => do
    let ((id,slice),ts) ← descriptor edit elem ptr len ts
    readLocals (i+1) (id::operands) (id::defs) (if slice then i::slices else slices) more ts
  | _,_ => none

def locals (i : Nat) := readLocals i [] [] []

def reserved := Views.Guards.helpers ++ ["vv_slice","vv_bytes","vv_mutbytes","vv_addr_range","uint8_t","size_t","uintptr_t","SIZE_MAX","alignof"]

private def stagedFlags (i : Nat) : List Scalar.Variable → List Scalar.Variable → Option (List Nat)
  | [],[] => some []
  | tmp::ts,dst::ds => do
    guard (dst.ty == tmp.ty.published)
    let rest ← stagedFlags (i+1) ts ds
    return if tmp.ty == .boolean then i::rest else rest
  | _,_ => none

def bound (args : List Formal) : Read (Nat × Test) := do
  let ⟨.variable id,test⟩ ← Objects.Parser.comparison | failure
  let some i := args.findIdx? (·.name == id) | failure
  let some ⟨.number ty,_,_⟩ := args[i]? | failure
  guard ((ty.test test).isSome)
  return (i,test)

private def alignment (args : List Formal) : Read Nat := do
  let op ← Read.named
  guard (op == "VV_IF_INVALID" || op == "if")
  let ptr ← Read.after "((uintptr_t)" Read.named
  let some i := args.findIdx? (·.name == ptr) | failure
  let some ⟨.reference elem ..,_,_⟩ := args[i]? | failure
  Read.equal (Read.after "% alignof(" Read.named) elem
  Read.skip ")) return false;"
  return i

private def ranges (args : List Formal) (guards : Views.Guards.Reader) (ts : Tokens) :=
  let (names,geometry,before,rest) := guards.parse ts
  let (refs,rest) := Scalar.TokenReader.many (alignment args) rest
  if refs.isEmpty then (names,geometry,before,rest) else
    let (later,more,after,tail) := guards.parse rest
    (names ++ later,geometry ++ refs ++ more,before ++ after,tail)

def parse (reg : Registry) (text : String) : Option Wrapper := do
  let (name,params,ts) ← signature reg text
  let (args,outs) := params.span (!·.shape.output)
  let outputs ← outs.mapM Formal.result?
  let (bounds,ts) := Scalar.Parser.refusals (bound args) ts
  let guards : Views.Guards.Reader := ⟨extent params, Scalar.Parser.Tuple.decline none, elements params⟩
  let (grouped,ids,shape,tests,tail) ← if ts matches .name "const" :: _ then do
      guard (outputs.all (·.ty == .u64))
      let [.view slot edit] := regions (args.map Formal.shape) | none
      let (g,rest) ← Views.Public.Parser.grouped slot edit (outputs.map Scalar.Variable.name) guards ts (ranges args)
      pure (some g,rest)
    else pure (none,ranges args guards ts)
  let (after,tail) := Scalar.Parser.refusals (bound args) tail
  let (operands,defs,slices,ts) ← locals 0 args tail
  let (call,end_) ← Scalar.Parser.Tuple.caller ts
  let temps := call.staged
  let names := [name,call.target] ++ params.flatMap Formal.names ++ defs ++ ids ++ temps.map Scalar.Variable.name
  guard (allDistinct (names ++ reserved))
  guard (call.supplied operands)
  let flags ← stagedFlags args.length temps outputs
  guard (Scalar.Parser.Tuple.publication none outputs temps (← Scalar.Parser.Tuple.decline none end_))
  return ⟨name,call.target,params.map Formal.shape,call.actuals.map Scalar.Actual.pointer,slices,shape,tests,call.status,flags,grouped,bounds ++ after⟩

end Parser

def wrapper (u : C.TranslationUnit) (name : String) : Option Wrapper := do
  let w ← Parser.parse (Declarations.registry u.declarations) (← u.definitions.getLast?)
  guard (w.name == name)
  return w

end Vive.C.Objects.Public
