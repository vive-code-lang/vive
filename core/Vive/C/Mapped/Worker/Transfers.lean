-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Scalars

namespace Vive.C.Mapped.Body
namespace Transfers
abbrev Paths := List (List Nat)

/-- Visit a consecutive run of members, consuming the C writes in order. -/
def fields (get : Nat → α → Paths → Option (α × Paths)) (first : Nat) (children : List α)
    (ps : Paths) : Option (List α × Paths) :=
  match children with
  | [] => some ([],ps)
  | a::as => do
    let (v,tail) ← get first a ps
    let (vs,rest) ← fields get (first+1) as tail
    return (v::vs,rest)

/-- A write at the current path transfers the whole value. Otherwise
    every field must be constructed from the corresponding source field. -/
def build (parts : α → Option (List α)) (join : α → List α → α)
    (height : Nat) (path : List Nat) (v : α) (ps : Paths) : Option (α × Paths) :=
  if ps.head? == some path then some (v,ps.drop 1)
  else match height with
    | 0 => none
    | n+1 => do
      let children ← parts v
      guard (!children.isEmpty)
      let (values,rest) ← fields (fun i => build parts join n (path++[i])) 0 children ps
      return (join v values,rest)

def copy (parts : α → Option (List α)) (join : α → List α → α) (v : α) (ps : Paths) : Option α := do
  let height := ps.foldl (fun best p => max best p.length) 0
  let (x,[]) ← build parts join height [] v ps | none
  return x

def values : Datum → Option (List Datum)
  | .product xs => some xs
  | _ => none

def assemble := fun (_ : Datum) (fields : List Datum) => Datum.product fields
def enclose : Nat → Datum → Datum
  | 0,x => x
  | n+1,x => enclose n (.product [x])

def enclosed (s : Cells) (src depth : Nat) (paths : Paths) : Option Datum := do
  let x ← copy values assemble (← s src) paths
  return enclose depth x
end Transfers
end Vive.C.Mapped.Body
