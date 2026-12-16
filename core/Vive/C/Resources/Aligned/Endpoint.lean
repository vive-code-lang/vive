-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Traversal

/-! Read a generated free through the object allocator table. Both
layout arguments name the same C element, and any visiting loop
uses that type for its payload cast. -/
namespace Vive.C.Resources.Aligned

open Scalar (Tokens)
open Scalar.Header (consume)

inductive Container where
  | buffer | slots
  deriving DecidableEq,Repr

def Container.kind : Container → Kind
  | .buffer => .buffer
  | .slots => .slots

structure Profile where
  container : Container
  element : String
  deriving DecidableEq,Repr

inductive Site where
  | cell | store (ofKind : Container)
  deriving DecidableEq,Repr

def Site.container : Site → Container
  | .cell => .buffer
  | .store kind => kind

structure Endpoint where
  receiver : Site
  element : String
  visit : Option Call
  deriving DecidableEq,Repr

def Endpoint.profile (e : Endpoint) : Profile := ⟨e.receiver.container,e.element⟩

private def readType (ts : Tokens) : Option (String × Tokens) := do
  let .name name :: ts ← consume ", sizeof(" ts | none
  let .name align :: ts ← consume "), _Alignof(" ts | none
  guard (name = align)
  return (name,← consume "), (vv_storage_allocator){vv_rt_object_allocate, vv_rt_object_deallocate});" ts)

private def header : Tokens → Option (Site × Tokens)
  | .name "vv_host_buffer_free" :: .symbol "(" :: .name "p" :: rest => some (.store .buffer,rest)
  | .name "vv_host_buffer_free" :: ts =>
    (consume "(&(vv_buffer){p->data,1,1}" ts).map (.cell,·)
  | .name "vv_host_slots_free" :: .symbol "(" :: .name "p" :: rest => some (.store .slots,rest)
  | _ => none

private def child : Tokens → Option ((Site × Call) × Tokens)
  | ts@(.name "while" :: _) => (bufferLoop ts).map fun (x,t) => ((.store .buffer,x),t)
  | ts@(.name "if" :: _) => (slotsLoop ts).map fun (x,t) => ((.store .slots,x),t)
  | ts => (cellVisit ts).map fun (x,t) => ((.cell,x),t)

def endpoint (ts : Tokens) : Option (Endpoint × Tokens) := do
  let visit := child ts
  let ts := visit.elim ts (·.2)
  let (site,ts) ← header ts
  let (ty,ts) ← readType ts
  if let some ((loc,call),_) := visit then
    guard (loc = site ∧ call.cast = ty)
  return (⟨site,ty,visit.map (·.1.2)⟩,ts)

end Vive.C.Resources.Aligned
