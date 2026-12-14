-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Names
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Direct
import Vive.Compiler.Correspondence.Framed.Indexed.Prepare
import Vive.Compiler.Correspondence.Framed.Indexed.Code

/-! The typed path of a nested assignment uses the names of the
    written fields and the saved operands of its original indices.
    Its two source boundaries precede ordinary cleanup. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
open Core
open Workers (Path Hop Label Spells)

/-- Replacement in an owned container. Exclusive children instead
    dispatch through a bounded adapter and the remaining row editor. -/
abbrev Composite (w : Store) := w.kind ≠ "view" ∧ w.kind ≠ "mutslice" ∧ ¬Simple w
def arguments (a : Assignment) := a.indices.map (·.value.saved)
def route (a : Assignment) := Workers.labels (a.indices.map fun x => (x.value.saved,x.fields))

structure Plan where
  root : Nat
  item : Nat
  indices : List Arg
  key : Arg
  mode : Workers.Mode
  tail : Path
  ty : Ty
  leaf : Ty
  yes : Nat
  no : Nat

def Plan.path (x : Plan) := Hop.cell x.key x.mode :: x.tail
def Plan.target (x : Plan) (ok : Bool) := if ok then x.yes else x.no

structure Declared (w : Store) (p : Frame.Order.Program) (q : CheckedProc) (a : Assignment) (x : Plan) : Prop where
  receiver : Capture.operand p.script w.receiver = .ok (.reg x.root)
  replacement : x.item = a.item
  indices : x.indices = arguments a
  ty : Views.kind q x.root = x.ty
  leaf : Views.kind q a.item = x.leaf
  selected : Spells p.graph.records q.decl.layoutSite x.ty (route a) x.path x.leaf
  committed : Capture.lookup p.script w.committed = .ok x.yes
  refused : Capture.lookup p.script w.refused = .ok x.no

def resolve (w : Store) (p : Frame.Order.Program) (q : CheckedProc) (a : Assignment) :
    Result {x // Declared w p q a x} := do
  let names := p.script
  match root : Capture.operand names w.receiver, yes : Capture.lookup names w.committed, no : Capture.lookup names w.refused with
  | .ok (.reg src),.ok y,.ok n =>
    let store := Views.kind q src
    let leaf := Views.kind q a.item
    let path ← Workers.parse p.graph.records q.decl.layoutSite store leaf (route a)
    match parts : path.val with
    | .cell head mode :: tail =>
      return ⟨⟨src,a.item,arguments a,head,mode,tail,store,leaf,y,n⟩,root,rfl,rfl,rfl,rfl,by
        change Spells _ _ _ _ (.cell head mode :: tail) _
        exact parts ▸ path.property,yes,no⟩
    | _ => throw "expected a leading subscript"
  | _,_,_ => throw "missing nested assignment boundary or receiver"

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
