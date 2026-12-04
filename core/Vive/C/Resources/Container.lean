-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Walk
import Vive.C.Resources.Header
import Vive.C.Resources.Traversal
import Vive.C.Destructors

/-! A standalone reader for a named storage destructor.
A vector with length zero calls the linked free helper on its
original allocation without visiting a child. -/
namespace Vive.C.Resources.Container

open Scalar (Tokens)

def storeAction (ts : Tokens) := (storage ts).map fun (kind,call,rest) => ((kind,call),rest)

structure Body where
  name : String
  kind : Kind
  call : Option Call
  deriving DecidableEq,Repr

def Body.parse (text : String) : Option Body := do
  let d ← Destructors.readWith storeAction text
  let [(kind,call)] := d.body | none
  guard (d.pointee = kind.cType ∧ d.parameter = "p")
  return ⟨d.name,kind,call⟩

def Body.run (body : Body) (header : String) (child : Call → Visit α β) (s : Storage) (data : List α) := do
  guard (s.kind = body.kind)
  let lib ← Header.read header
  return ← s.dispose lib.link data (body.call.map child)

theorem Body.empty_buffer (rt : Header.Checked header) (child : Call → Visit α β) (data : List α) :
    (Body.mk fn .buffer invoke).run header child ⟨ptr,cap,0,.buffer⟩ data =
      some ⟨⟨none,0,0,.buffer⟩,⟨ptr,cap⟩,data,[]⟩ := by
  simp [Body.run,guard,Storage.kind,Phase.kind,rt.parsed,Header.links,Storage.empty_buffer]

def call (text name header : String) (child : Call → Visit α β) (s : Storage) (data : List α) := do
  let body ← Body.parse text
  guard (body.name = name)
  body.run header child s data

theorem empty_buffer (hit : Body.parse text = some ⟨symbol,.buffer,invoke⟩) (rt : Header.Checked header)
    (child : Call → Visit α β) (data : List α) :
    call text symbol header child ⟨ptr,cap,0,.buffer⟩ data =
      some ⟨⟨none,0,0,.buffer⟩,⟨ptr,cap⟩,data,[]⟩ := by
  simp [call,hit,guard,Body.empty_buffer rt]

end Vive.C.Resources.Container
