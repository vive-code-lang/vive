-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.WorkerSource
import Vive.C.Compaction.Parser
import Vive.Compiler.Correspondence.Equality
import Vive.Compiler.Optimization.Exchange.Unit

/-! Read one complete buffer endpoint transfer from the active worker.
Bind the element type, both operands and continuations to the
selected instruction. The postincrement and predecrement give the
two operations different resident addresses. -/
namespace ViveProofs.Renderer.BufferEnd
open Vive Core Core.Native
open C.Scalar (Place Tokens)
open C.Compaction (jump)
open C.Read (load equal skip after accept)
open Compiler.Optimization.Exchange (signature)

structure Packet where
  put : Bool
  store : Place
  item : Place
  element : String
  copy : Bool
  yes : String
  no : String
  deriving DecidableEq

private def cell (b : Place) (put : Bool) : C.Read String := do
  let ty ← after "((" C.Read.named
  equal (after "*)" load) (.field b "data")
  equal (after (if put then ")[" else ")[--") load) (.field b "len")
  skip (if put then "++]" else "]")
  return ty

private def operands (b : Place) (put copy : Bool) : C.Read (String × Place) := do
  let between := if copy then "), &(" else "="
  if put then return (← cell b true,← after between load)
  let v ← load
  return (← after between (cell b false),v)

private def gate (b : Place) : C.Read Bool := do
  if ← accept "<" then
    equal load (.field b "cap")
    return true
  skip "!= 0"
  return false

private def snapshot (b : Place) (no : String) : C.Read Packet := do
  let .name ty :: _ ← get | failure
  let (elem,v) ← C.Storage.Parser.snapshot ty (cell b true) load
  guard (ty == elem)
  return ⟨true,b,v,ty,false,← after "}" jump,no⟩

def parse : Tokens → Option Packet := C.Read.complete do
  let .field b "len" ← after "if (!(" load | failure
  let put ← gate b
  let no ← after "))" jump
  if put then
    if ← accept "{" then return ← snapshot b no
  let copy ← accept "memcpy(&("
  let (ty,v) ← operands b put copy
  skip (if copy then "), sizeof(" ++ ty ++ "));" else ";")
  return ⟨put,b,v,ty,copy,← jump,no⟩

structure Request where
  put : Bool
  buf : Nat
  value : Nat
  yes : Nat
  no : Nat
  deriving DecidableEq

def request : Instr → Option Request
  | .step (.put b v) y n => some ⟨true,b,v,y,n⟩
  | .step (.take b v) y n => some ⟨false,b,v,y,n⟩
  | _ => none

def Request.op (r : Request) : Op := if r.put then .put r.buf r.value else .take r.buf r.value

def Request.code (r : Request) : Instr := .step r.op r.yes r.no

structure Binding (e : Emitter) (pc : Nat) (r : Request) (b : Packet) where
  site : e.proc.code[pc]? = some r.code
  elem : Ty
  table : (e.proc.decl.slots[r.buf]?.map (·.ty)) = some (Ty.buf elem)
  item : (e.proc.decl.slots[r.value]?.map (·.ty)) = some elem
  separate : r.buf ≠ r.value
  lhs : C.Scalar.Parser.parsePlace (e.place r.buf) = some b.store
  rhs : C.Scalar.Parser.parsePlace (e.place r.value) = some b.item
  ty : b.element = e.layout.ctype elem
  copy : b.copy = (e.layout.hostBinding elem).isSome
  moved : b.put = r.put
  yes : b.yes = C.label r.yes
  no : b.no = C.label r.no

def bind? (e : Emitter) (pc : Nat) (r : Request) (b : Packet) : Option (Binding e pc r b) := do
  match item : e.proc.decl.slots[r.value]?.map (·.ty) with
  | none => none
  | some t =>
    if h : e.proc.code[pc]? = some r.code ∧ (e.proc.decl.slots[r.buf]?.map (·.ty)) = some (Ty.buf t) ∧ r.buf ≠ r.value then
      if p : C.Scalar.Parser.parsePlace (e.place r.buf) = some b.store ∧ C.Scalar.Parser.parsePlace (e.place r.value) = some b.item then
        if types : b.element = e.layout.ctype t ∧ b.copy = (e.layout.hostBinding t).isSome then
          if k : b.put = r.put ∧ b.yes = C.label r.yes ∧ b.no = C.label r.no then
            return ⟨h.1,t,h.2.1,item,h.2.2,p.1,p.2,types.1,types.2,k.1,k.2.1,k.2.2⟩
    none

def packet (u : C.TranslationUnit) (e : Emitter) (profile : C.Service.Profile) (pc : Nat) :=
  C.WorkerSource.readAt parse u.definitions profile (signature e) (C.label pc)

structure Linked (out : Compiler.Rendered.Emitted l) (f : Optimizer.Workers.Frame) (profile : C.Service.Profile) (pc : Nat) where
  input : Request
  block : Packet
  parsed : packet out.unit (l.emitter f) profile pc = some block
  selected : Binding (l.emitter f) pc input block

def inspect (out : Compiler.Rendered.Emitted l) (f : Optimizer.Workers.Frame) (profile : C.Service.Profile) (pc : Nat) :
    Option (Linked out f profile pc) := do
  let r ← request (← f.proc.code[pc]?)
  match h : packet out.unit (l.emitter f) profile pc with
  | none => none
  | some b => return ⟨r,b,h,← bind? (l.emitter f) pc r b⟩

end ViveProofs.Renderer.BufferEnd
