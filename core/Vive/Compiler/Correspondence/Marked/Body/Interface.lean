-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Aggregate

/-!
# Ownership at the procedure boundary

Parameters occupy their declared lanes in source order. The callee
holds the taking inputs before executing an entry guard. An owning
return transfers its active value out of the pending stack. A
copyable product or sum occupies its canonical lanes, while a result
with an owning payload uses one nominal alternative.
-/
namespace Vive.Compiler.Correspondence.Marked.Body
open Core

private def view : Surface.Ty → Bool
  | .view _ | .host _ | .hostSlice _ => true
  | _ => false

def arity (types : Surface.TypeEnv) (ty : Surface.Ty) : Result Nat :=
  if physical types ty || view ty then .ok 1
  else (layoutOf types ty).map (·.width)

structure Parameter where
  token : Surface.Token
  mode : Surface.ParamMode
  ty : Surface.Ty
  slot : Nat
  width : Nat

structure Interface where
  params : List Parameter
  ports : Ports

def interface (c : Expression.Source) : Result Interface := do
  let .function fn := c.fn.decl.value | throw "requires a function"
  let mut params := []
  let mut position := 0
  for (param, i) in fn.params.zipIdx do
    let ty := c.fn.params[i]!.2
    let size ← arity c.types ty
    params := ⟨param.name,param.mode,ty,position,size⟩ :: params
    position := position + size
  let size ← arity c.types c.fn.result
  let shape := if physical c.types c.fn.result then Encoding.stored else .flat (size-2)
  return ⟨params.reverse,⟨position,position+1,shape⟩⟩

private def place (c : Expression.Source) (p : Parameter) : Action Unit := do
  let v := Atom.input p.slot
  match p.mode with
  | .view | .edit => grant p.token p.ty (p.mode == .view) v
  | .take => bindName p.token (← receive c p.token.toSite.key p.ty v)
  | .value => missing "requires an owner parameter mode"

/-- Taking arguments are already in the callee's custody when the first
scalar or compound entry guard is evaluated. -/
def entry (c : Expression.Source) (frame : Interface) : Action Unit := do
  for p in frame.params do
    if physical c.types p.ty then place c p
  for p in frame.params do
    if physical c.types p.ty then continue
    if view p.ty then
      bindName p.token (.atom (.input p.slot))
    else
      let inputs := (List.range' p.slot p.width).map Atom.input
      let data ← if p.ty matches .result .. then pure (.packed p.ty inputs) else decode c.types p.ty inputs
      inspect c.types p.token.toSite p.ty data
      bindName p.token data

private def writeLanes (base : Nat) (values : List Atom) : Action Unit :=
  publish (.output (values.zipIdx.map fun (v,i) => ⟨base+i,v⟩))

def returns (c : Expression.Source) (site : Surface.Site) (out : Datum) : Action Unit := do
  let ports := (← readResult (interface c)).ports
  match c.fn.result, out with
  | .result good bad, .result ok value =>
    let active := if ok then good else bad
    if physical c.types active then
      let owner ← give active value
      publish (.output (ports.outputs ok owner))
    else if c.types.isScalar active then
      let v ← word value
      if ok then publish (.success v) else refuse c site .errorReturn v
    else writeLanes ports.tag (← lanes c.types c.fn.result out)
  | ty, value =>
    if physical c.types ty then writeLanes ports.tag [← give ty value]
    else writeLanes ports.tag (← lanes c.types ty value)

end Vive.Compiler.Correspondence.Marked.Body
