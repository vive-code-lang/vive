-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Views.Path

/-! Read each successful field loan at its lexical instruction and
    locate the typed read reached after the last loan. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Views
open Core Reference
open Frame.Order (Increasing Reached)

structure Endpoint where
  key : Key
  slot : Nat

def element (q : CheckedProc) (src : Nat) := match kind q src with
  | .view _ t => some t
  | _ => none

def locate (p : Frame.Order.Program) (q : CheckedProc) (table : Sites p q) (stop : Nat) (leaf : Ty)
    (target : ObjectShape) (ty : Ty) (shape : ObjectShape) (src : Nat) (point : Key) :
    (xs : List (Part Key)) → Result {l : Endpoint // Route p q stop leaf target l.key l.slot ty shape src point xs}
  | [] =>
    if ok : point.ready = stop ∧ ty = leaf ∧ shape = target then
      .ok ⟨⟨point,src⟩,by obtain ⟨last,rfl,rfl⟩ := ok; exact .last last⟩
    else .error "different row at final lookup"
  | part::rest =>
    match h : p.read point.ready with
    | some (.step (.object (.project dst from_ actual pr)) y n) => do
      let end_ := part.next stop
      let some child := element q dst | throw "missing projected element type"
      let fields ← checkFields part p.graph.records ty child pr
      if inputs : from_ = src ∧ actual = point.arg ∧ pr.parent = shape then
        if order : point.ready < end_.ready ∧ (n ≤ point.ready ∨ end_.ready < n) ∧
            Increasing p point.ready end_.ready ∧ dst < q.decl.slots.length then
          let keep ← Frame.Order.throughout table.pcs point.ready end_.ready (transmits p.graph dst)
          match made : ObjectShape.ofType p.graph.records child with
          | .error e => throw e
          | .ok fmt =>
            let next ← locate p q table stop leaf target child fmt dst end_ rest
            return ⟨next.val,by
              obtain ⟨_,_,path⟩ := fields.down.resolved
              cases Except.ok.inj (path.resolution.destination.symm.trans made)
              obtain ⟨rfl,rfl,rfl⟩ := inputs
              obtain ⟨lt,no,forward,size⟩ := order
              exact .via ⟨⟨y,n,h,no⟩,lt,size,forward,keep.down⟩ path next.property⟩
        else throw s!"different projection interval at {point.ready}"
      else throw s!"different projected row at {point.ready}"
    | _ => .error s!"missing projected member at {point.ready}"

structure Command where
  ix : Arg
  yes : Nat
  no : Nat

def Command.op (c : Command) (dst : Nat) (l : Endpoint) (target : ObjectShape) : Op :=
  .object (.read dst l.slot c.ix target)

structure Reads (p : Frame.Order.Program) (q : CheckedProc) (pc dst : Nat) (l : Endpoint)
    (target : ObjectShape) (c : Command) : Prop where
  read : q.code[pc]? = some (.step (c.op dst l target) c.yes c.no)
  arg : Same q pc c.ix l.key.arg
  inputs : Runnable p.graph q pc (c.op dst l target) (states p.graph q)
  output : dst < q.decl.slots.length

private def inspect (p : Frame.Order.Program) (q : CheckedProc) (table : Sites p q)
    (dst : Nat) (l : Endpoint) (s : ObjectShape) (pc : Nat) : Result (PLift (∃ c, Reads p q pc dst l s c)) :=
  match h : q.code[pc]? with
  | some (.step (.object (.read slot src ix shape)) y n) =>
    letI := same table.pcs.homes pc
    let c := Command.mk ix y n
    if op : slot = dst ∧ src = l.slot ∧ shape = s ∧ Same q pc ix l.key.arg then
      if ready : Runnable p.graph q pc (c.op dst l s) table.states ∧ dst < q.decl.slots.length then
        .ok ⟨c,by rw [op.1,op.2.1,op.2.2.1] at h; exact h,op.2.2.2,table.flow ▸ ready.1,ready.2⟩
      else .error s!"unavailable projected lookup at {pc}"
    else .error s!"different projected lookup at {pc}"
  | _ => .error s!"missing projected lookup at {pc}"

def Arrives (p : Frame.Order.Program) (q : CheckedProc) (stop dst : Nat) (l : Endpoint) (s : ObjectShape) :=
  ∀ pc, Reached p q stop pc → Approach p q stop (fun pc => ∃ c, Reads p q pc dst l s c) pc

def arrival (p : Frame.Order.Program) (q : CheckedProc) (table : Sites p q) (stop dst : Nat) (l : Endpoint)
    (s : ObjectShape) : Result (PLift (Arrives p q stop dst l s)) :=
  table.each stop _ (approach p q table stop _ (inspect p q table dst l s) q.code.size)

end Vive.Compiler.Correspondence.Framed.Indexed.Views
