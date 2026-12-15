-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.State
import Vive.C.Views.Admission
import Vive.C.Scalar.Adapter.Signature

namespace Vive.C.Objects.Public
open Scalar (Tokens)
open Declarations (Registry)
open Views (Region)

/-- A declaration in the public pointer-and-count ABI. Geometry
    comes from the element type token and the active C declarations. -/
inductive Shape where
  | number (ty : Storage)
  | span (edit : Bool) (element : String) (width alignment : Nat)
  | reference (element : String) (width alignment : Nat)
  | result (ty : Storage)
  deriving DecidableEq, Repr

def Shape.region (i : Nat) : Shape → Option Region
  | .number _ => none
  | .span edit .. => some (.view i edit)
  | .reference .. => some (.view i false)
  | .result _ => some (.view i true)

def Shape.stride : Shape → Nat
  | .number _ => 0
  | .span _ _ width _ | .reference _ width _ => width
  | .result k => k.width

def Shape.align : Shape → Nat
  | .span _ _ _ n | .reference _ _ n => n
  | _ => 1

def Shape.checked : Shape → Bool
  | .reference .. => true
  | .span _ _ width alignment => width != 1 || alignment != 1
  | _ => false

def Shape.output : Shape → Bool
  | .result _ => true
  | _ => false

def positions (ps : List Shape) (take_ : Shape → Bool) := (List.range ps.length).filter (fun i => ps[i]?.any take_)
def regions (ps : List Shape) := ps.zipIdx.filterMap fun (p,i) => p.region i

structure Formal where
  shape : Shape
  name : String
  extent : Option String := none
  deriving Repr, DecidableEq

def Formal.names (f : Formal) := f.name :: f.extent.toList

def Formal.result? (f : Formal) := match f.shape with
  | .result ty => some (Scalar.Variable.mk (Machine.ctype ty) f.name true)
  | _ => none

namespace Parser

private def borrow (reg : Registry) (ty ptr : String) (edit : Bool) (count : Option String) : Option Formal := do
  let s ← Objects.layout reg ty
  guard (Scalar.Lexer.identifier ptr && count.all Scalar.Lexer.identifier)
  guard (0 < s.size && s.size < 2^64 && 0 < s.alignment && s.alignment < 2^64)
  let shape := if count.isSome then Shape.span edit ty s.size s.alignment else .reference ty s.size s.alignment
  return ⟨shape,ptr,count⟩

private def parameter (reg : Registry) (ts : Tokens) : Option (Formal × Tokens) := do
  let (edit,ts) := match ts with | .name "const" :: rest => (false,rest) | _ => (true,ts)
  match ts with
  | .name ty :: .symbol "*" :: .name ptr :: .symbol "," :: .name "size_t" :: .name count :: tail =>
    return (← borrow reg ty ptr edit (some count),tail)
  | .name ty :: .symbol "*" :: .name ptr :: tail =>
    unless edit do return (← borrow reg ty ptr false none,tail)
    guard (Scalar.Lexer.identifier ptr)
    return (⟨.result (← Storage.named ty),ptr,none⟩,tail)
  | .name ty :: .name id :: tail =>
    guard (Scalar.Lexer.identifier id)
    return (⟨.number (← Storage.named ty),id,none⟩,tail)
  | _ => none

def signature (reg : Registry) (text : String) : Option (String × List Formal × Tokens) := do
  let (none,name,args,ts) ← Scalar.Parser.Tuple.functionWith (parameter reg) text | none
  return (name,args,ts)

/-- A helper argument identifies a range only if it uses the exact
    declared base and byte length, including the element multiplier. -/
def extent (params : List Formal) (tokens : Tokens) : Option (Region × Tokens) := do
  let .name ptr :: .symbol "," :: ts := tokens | none
  let i ← params.findIdx? (·.name == ptr)
  let p ← params[i]?
  let tail ← match p.shape,ts with
    | .span .., .name count :: .symbol "*" :: .name "sizeof" :: .symbol "*" :: .name data :: rest => do
      guard (data == ptr && p.extent == some count)
      some rest
    | .span _ _ 1 _, .name count :: rest => do
      guard (p.extent == some count)
      some rest
    | .reference .., .name "sizeof" :: .symbol "*" :: .name data :: rest
    | .result _, .name "sizeof" :: .symbol "*" :: .name data :: rest => do
      guard (data == ptr)
      some rest
    | _,_ => none
  return (← p.shape.region i,tail)

end Parser

end Vive.C.Objects.Public
