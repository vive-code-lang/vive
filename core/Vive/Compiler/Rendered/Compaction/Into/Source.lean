-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Library.VectorInto.Recover
import Vive.Core.Reference.Library.VectorInto.View
import Vive.Core.Reference.Library.VectorInto.Release
import Vive.Core.Typing.Operands

/-! Identify consuming-vector methods by their selected operations
and public frame. Recovery carries its actual checked finish callee. -/
namespace Vive.Compiler.Rendered.Compaction.Into
open Core Reference.Library

inductive Kind where
  | begin_
  | query (op : VectorInto.Query)
  | view
  | recover (finish : String)
  | release
  deriving DecidableEq

def Kind.name : Kind → String
  | .begin_ => "iter"
  | .query (.pop false) => "next"
  | .query (.pop true) => "next_back"
  | .query .length => "len"
  | .view => "slice"
  | .recover _ => "remaining"
  | .release => "release_empty"

structure Types where
  element : Ty
  wrapper : Ty

def Kind.parameters (m : Kind) (t : Types) : List (Ty × Bool) :=
  let it := (t.wrapper,true)
  match m with
  | .begin_ => [(.buf t.element,true),(t.wrapper,false)]
  | .query (.pop _) => [it,(t.element,false)]
  | .query .length => [(.ref t.wrapper,true),(.word,false)]
  | .view => [(.ref t.wrapper,true),(.slice t.element,false)]
  | .recover _ => [it,(.buf t.element,false)]
  | .release => [it]

def Kind.locals (m : Kind) (t : Types) : List Ty :=
  let cursor := Ty.compact t.element
  match m with
  | .query .length => [.ref cursor]
  | .view => [.ref cursor,.word]
  | .release => [.buf t.element,cursor,.word]
  | _ => [cursor]

def Frame (p : Checked) (q : CheckedProc) (t : Types) (m : Kind) :=
  (Typing.env p q.decl default).fields t.wrapper = some [.compact t.element] ∧
    q.decl.args.map (fun x => (x.ty,x.live)) = m.parameters t ∧ q.decl.locals.map (·.ty) = m.locals t

instance : Decidable (Frame p q t m) := by unfold Frame; infer_instance

def Meaning (g : Checked) (q : CheckedProc) : Kind → Type
  | .begin_ => PLift (VectorInto.Begins q)
  | .query k => PLift (k.Certificate q)
  | .view => PLift (VectorInto.View q)
  | .recover n => {c : VectorInto.Recovery g q // c.finish.name = n}
  | .release => PLift (VectorInto.Finalize q)

def inspect? (p : Checked) (q : CheckedProc) : Option (Σ m, Meaning p q m) := do
  if let some proof := body? q VectorInto.startCode 1 then return ⟨.begin_,proof⟩
  for k in [VectorInto.Query.length,.pop false,.pop true] do
    if let some proof := body? q k.code 1 then return ⟨.query k,proof⟩
  if let some proof := body? q VectorInto.viewCode 2 then return ⟨.view,proof⟩
  if let some proof := body? q VectorInto.releaseCode 3 then return ⟨.release,proof⟩
  let r ← VectorInto.Recovery.read? p q
  return ⟨.recover r.finish.name,⟨r,rfl⟩⟩

structure Source (g : Checked) (n : String) where
  proc : CheckedProc
  found : g.findProc? n = some proc
  kind : Kind
  types : Types
  frame : Frame g proc types kind
  body : Meaning g proc kind

def item? (q : CheckedProc) : Option Ty :=
  q.decl.locals.findSome? fun s => match s.ty.referent with | .compact ty => some ty | _ => none

def source (g : Checked) (name : String) : Option (Source g name) := do
  match h : g.findProc? name with
  | none => none
  | some proc =>
    let el ← item? proc
    let ⟨m,proof⟩ ← inspect? g proc
    let slot := if m = .begin_ then 1 else 0
    let types := Types.mk el (← proc.decl.args[slot]?).ty.referent
    if ok : Frame g proc types m then return ⟨proc,h,m,types,ok,proof⟩
    none

def sources (g targets : Checked) (drains : List String) : List (Σ name,Source g name) :=
  targets.procs.filterMap fun q => do
    let _ ← item? q
    let name := q.decl.name
    -- Drain methods use the same cursor bodies and have their own report.
    guard (!drains.contains name)
    return ⟨name,← source g name⟩

end Vive.Compiler.Rendered.Compaction.Into
