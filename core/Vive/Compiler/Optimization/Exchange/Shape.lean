-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Exchange.Site

/-! The leaf layout has two inputs. One comes from the supplied
translation unit's type declarations. The other expands the moved
type in the selected Core graph, using the worker's native names. -/
namespace Vive.Compiler.Optimization.Exchange
open Core Native
open C.Compaction.Rearrange (Path Leaf Exchange fields)

def sourceLeaves (e : Emitter) : Nat → Ty → Path → Option (List Leaf)
  | 0,_,_ => none
  | n+1,ty,path => do
    let name := e.layout.ctype ty
    match ty with
    | .named id args =>
      let record ← e.graph.records.find? (·.name == id)
      guard (!record.isHostOwned)
      if !record.cases.isEmpty then return [⟨path,name,false⟩]
      let leaves ← (record.fieldsAt args).zipIdx.mapM fun (member,i) =>
        sourceLeaves e n member.ty (path++[C.Resources.memberName i])
      return leaves.flatten
    | .array .. | .cell _ => return [⟨path,name,false⟩]
    | _ => fields [] 2 name path

def movedType (q : Request) (e : Emitter) (p : Plan) : Option Ty := do
  match q.move with
  | .member _ f _ =>
    let fs ← (concreteFields e.graph p.elem).toOption
    return (← fs[f]?).ty
  | _ => some p.elem

def fixedLayout (ts : C.Resources.Types) (e : Emitter) (p : Plan) : Prop :=
  match p.storage with
  | .fixed n => ts.lookup (e.layout.ctype (.array n p.elem)) = some (C.Resources.Layout.array n p.expected.element)
  | _ => True

instance : Decidable (fixedLayout ts e p) := by unfold fixedLayout; split <;> infer_instance

def supplied (e : Emitter) (ty : Ty) (item : Option Nat) :=
  item.all fun i => (e.proc.decl.slots[i]?.map (·.ty)) == some ty

structure Typed (ts : C.Resources.Types) (q : Request) (e : Emitter) (p : Plan) (ops : Exchange) where
  ty : Ty
  selected : movedType q e p = some ty
  item : supplied e ty q.move.other
  fixed : fixedLayout ts e p
  name : e.layout.ctype ty = ops.element
  layout : sourceLeaves e (ts.length+1) ty [] = some ops.leaves

def typed (ts : C.Resources.Types) (q : Request) (e : Emitter) (p : Plan) (ops : Exchange) :
    Option (Typed ts q e p ops) := do
  match found : movedType q e p with
  | none => none
  | some ty =>
    if ok : supplied e ty q.move.other ∧ fixedLayout ts e p ∧ e.layout.ctype ty = ops.element ∧
        sourceLeaves e (ts.length+1) ty [] = some ops.leaves then
      return ⟨ty,found,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩
    none

structure CheckedSite (ts : C.Resources.Types) (e : Emitter) (pc : Nat) (site : Site) (block : C.Exchange.Block) where
  plan : Plan
  source : site.request.plan? e pc = some plan
  separate : site.request.move.other ≠ some site.request.store
  body : C.Exchange.Match ts plan.expected block (C.label site.yes) (C.label site.no)
  types : Typed ts site.request e plan body.words

def Site.check (ts : C.Resources.Types) (e : Emitter) (pc : Nat) (site : Site) (block : C.Exchange.Block) :
    Option (CheckedSite ts e pc site block) :=
  match s : site.request.plan? e pc with
  | some plan =>
    if neq : site.request.move.other ≠ some site.request.store then do
      let b ← C.Exchange.Match.check ts plan.expected block (C.label site.yes) (C.label site.no)
      return ⟨plan,s,neq,b,← typed ts site.request e plan b.words⟩
    else none
  | none => none

end Vive.Compiler.Optimization.Exchange
