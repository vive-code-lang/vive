-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.Extents
import Vive.C.Scalar.Invocation

namespace Vive.C.Objects.Group
open Machine (Code Slots Vars index)
open Scalar (Invocation Actual)

inductive Statement where
  | atom (block : Machine.Block)
  | call (site : Invocation)
  deriving Repr

def lookup (c : Code) (pc : String) : Option Statement := do
  if let some b := c.fetch pc then return .atom b
  let (site,[]) ← Scalar.Parser.invocation (← c.worker.fetch pc) | none
  return .call site

structure Route where
  slot : Nat
  pointer : Bool
  deriving DecidableEq, Repr

def bindActual (vs : Vars) (actual : Actual) (formal : Variable) : Option Route := do
  let i ← index vs actual.place
  let v ← vs[i]?
  guard (actual.pointer == formal.pointer && v.ty == formal.ty)
  guard (!actual.pointer || formal.constant || !v.constant)
  return ⟨i,actual.pointer⟩

/-- The value/result convention is sound for distinct reference
    arguments. Pointees stored in descriptors share the byte heap. -/
def routes (vs formals : Vars) (site : Invocation) : Option (List Route) := do
  guard (site.args.length == formals.length)
  let rs ← (site.args.zip formals).mapM fun (a,v) => bindActual vs a v
  guard (decide (((rs.filter Route.pointer).map Route.slot).Nodup))
  return rs

def Route.pass (s : Slots) (r : Route) := if r.pointer then s[r.slot]? else s[r.slot]?.join.map some
def gather (s : Slots) (rs : List Route) := (rs.mapM (Route.pass s)).map List.toArray

/-- An updated pointed-to parameter is visible again at its
    caller's physical home on either return flag. -/
def restore (s child : Slots) (rs : List Route) : Slots :=
  Array.ofFn fun i : Fin s.size =>
    match rs.zipIdx.find? (fun (r,_) => r.slot == i.val && r.pointer) with
    | some (_,j) => child[j]!
    | none => s[i]

end Vive.C.Objects.Group
