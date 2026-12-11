-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Parents.Primary
import Vive.Compiler.Correspondence.Framed.Indexed.Parents.Agreement
import Vive.Compiler.Correspondence.Framed.Programs

/-! Compose the interpretations of materialized operands. Each
    producer must belong to the same source program and agree with
    the requested expression down to its individual token sites. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Parents
open Core
open Surface (Expr)

inductive Producer where
  | view (x : Views.Query)
  | resident (x : Residents.Query)
  | cell (x : Cells.Query)
  | field (x : Fields.Query)

def producers (plan : Framed.Program) :=
  plan.views.toList.map Producer.view ++ plan.residentReads.toList.map Producer.resident ++
    plan.lookups.toList.map Producer.cell ++ plan.fieldReads.toList.map Producer.field

def Producer.expr : Producer → Expr
  | .view x | .resident x | .field x => x.path.rebuild
  | .cell x => x.expr

def Producer.output : Producer → String
  | .view x | .resident x | .field x | .cell x => x.output

private def choose (dst : String) (expr : Expr) :
    (pool : List Producer) → Result {a // a ∈ pool ∧ a.expr = expr}
  | [] => .error s!"missing enclosing expression for '{dst}'"
  | item::xs => do
    if item.output == dst then
      if let some same := agrees item.expr expr then return ⟨item,List.mem_cons_self ..,same.down⟩
    let next ← choose dst expr xs
    return ⟨next.val,List.mem_cons_of_mem _ next.property.1,next.property.2⟩

inductive Plan (pool : List Producer) (p : Frame.Order.Program) (q : CheckedProc) : Expr → Mark → Prop
  | view (mem : Producer.view x ∈ pool) (site : Views.Located x p q r) : Plan pool p q x.path.rebuild (.view r)
  | resident (mem : Producer.resident x ∈ pool) (site : Residents.Located x p q r) : Plan pool p q x.path.rebuild (.resident r)
  | direct (mem : Producer.cell x ∈ pool) (kind : x.snapshot = false) (site : Cells.Prepared x p q l) (load : Single x p q l m)
      (source : Named x p q l) : Plan pool p q x.expr m
  | index (mem : Producer.cell x ∈ pool) (kind : x.snapshot = true) (site : Cells.Prepared x p q l) (load : Single x p q l m)
      (parent : Plan pool p q x.owner base) (held : Captures base p q l) : Plan pool p q x.expr m
  | field (mem : Producer.field x ∈ pool) (site : Field.Located x p q f)
      (parent : Plan pool p q x.owner base) (held : MemberOf base p q f) : Plan pool p q x.path.rebuild f.mark

def resolve (pool : List Producer) (p : Frame.Order.Program) (q : CheckedProc) (sites : Sites p q) :
    Nat → String → (e : Expr) → Result {m // Plan pool p q e m}
  | 0,_,_ => .error "missing initial producer in a materialized path"
  | fuel+1,dst,e => do
    let ⟨source,mem,same⟩ ← choose dst e pool
    match source,mem,same with
    | .view x,h,expr =>
      let r ← Views.locatePath x p q sites
      return ⟨.view r.val,expr ▸ Plan.view h r.property⟩
    | .resident x,h,expr =>
      let r ← Residents.locatePath x p q sites
      return ⟨.resident r.val,expr ▸ Plan.resident h r.property⟩
    | .cell x,h,expr =>
      let l ← Cells.layout x sites.checks
      let m ← single x p q sites l.val
      if tag : x.snapshot then
        let parent ← resolve pool p q sites fuel x.input x.owner
        let old ← supply parent.val p q sites l.val.src l.val.index.first l.val.pc
        return ⟨m.val,expr ▸ Plan.index h tag l.property m.property parent.property old.down⟩
      else
        let root ← named x p q sites l.val
        return ⟨m.val,expr ▸ Plan.direct h (by simp_all) l.property m.property root.down⟩
    | .field x,h,expr =>
      let f ← locateField x p q sites
      let parent ← resolve pool p q sites fuel x.input x.owner
      let old ← supply parent.val p q sites f.val.copy.src f.val.pc f.val.pc
      return ⟨f.val.mark,expr ▸ Plan.field h f.property parent.property old.down⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Parents
