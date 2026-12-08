-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Capture
import ViveProofs.Libraries.IndexedSort.Keys.Inspect
import ViveProofs.Libraries.IndexedSort.Keys.Declared

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library
open Keys (Key)
open ViveProofs.Objects (Window)

def type? (q : CheckedProc) := q.decl.args.head?.map (·.ty)

/-- The sort and its comparator are checked against the nominal shape
    and order fields of the actual concrete call. -/
structure Typed (files : Vive.Source.Files) (root : String) (mode : Form) where
  ty : Ty
  shape : ObjectShape
  key : Key
  program : Capture files root mode shape key.order
  signature : type? program.callee.proc = some (.view true ty)
  layout : ObjectShape.ofType program.graph.records ty = .ok shape
  projection : Keys.Declared program.graph.records ty shape key

def inspect (p : Checked) (q : CheckedProc) (shape : ObjectShape) (key : Key) : Result (Sorter p q shape key.order) := do
  let some g := kernel? p q | throw "sort: unsupported ordering algorithm"
  let some workers := workers? g shape | throw "sort: unsupported element access"
  let some cmp := Keys.inspect p workers.reference.proc key shape | throw "sort: unsupported comparison"
  return ⟨g,workers,cmp.down.comparator⟩

def certify (files : Vive.Source.Files) (root : String) (mode : Form := .borrowed) : Result (Typed files root mode) := do
  let s ← caller files root mode
  match signature : type? s.callee.proc with
  | some (.view true ty) =>
    match layout : ObjectShape.ofType s.graph.records ty with
    | .error err => throw err
    | .ok shape =>
      let some k := Keys.readKey s.graph.records shape ty | throw s!"sort: unsupported key type '{ty.spelling}'"
      let body ← s.body mode shape
      let sorter ← inspect s.graph s.callee.proc shape k.val
      return ⟨ty,shape,k.val,⟨s,body.down,sorter⟩,signature,layout,k.property⟩
  | _ => throw "sort: expected a mutable typed view"

def Typed.window (c : Typed files root mode) (v : ByteView) : Window := ⟨c.shape,v⟩

theorem Typed.borrowed (c : Typed files root .borrowed) (backed : (c.window v).storable m)
    (size : v.length < UInt64.size) :
    ∃ ok t, c.program.Readback pol (input (c.window v)) m ok (input (c.window v)) t ∧
      Outcome (c.window v) c.key.order m ok t := by
  obtain ⟨_,ok,_,t,ran,rfl,post⟩ := c.program.borrowed backed size
  exact ⟨ok,t,c.program.readback ran,post⟩

theorem Typed.opened (c : Typed files root .opened) (backed : Interleaving.valid m data) (external : data.external) (size : n < UInt64.size) :
    ∃ ok t, c.program.Readback pol (Opened.args data n false) m ok (Opened.args data n ok) t ∧
      if Opened.permits c.shape data n then Outcome (c.window (Opened.view data n)) c.key.order m ok t
      else ok = false ∧ t = m :=
  c.program.opened backed external size

end ViveProofs.Libraries.IndexedSort
