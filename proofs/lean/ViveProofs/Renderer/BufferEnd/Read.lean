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
open C.Scalar.Header (consume)
open C.Compaction (place jump)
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

private def cell (b : Place) (put : Bool) (ts : Tokens) : Option (String × Tokens) := do
  let .name ty :: ts ← consume "((" ts | none
  let (data,ts) ← place (← consume "*)" ts)
  let (len,ts) ← place (← consume (if put then ")[" else ")[--") ts)
  guard (data == .field b "data" && len == .field b "len")
  return (ty,← consume (if put then "++]" else "]") ts)

private def operands (b : Place) (put copy : Bool) (ts : Tokens) : Option (String × Place × Tokens) := do
  let between := if copy then "), &(" else "="
  if put then
    let (ty,ts) ← cell b true ts
    let (v,ts) ← place (← consume between ts)
    return (ty,v,ts)
  let (v,ts) ← place ts
  let (ty,ts) ← cell b false (← consume between ts)
  return (ty,v,ts)

private def gate (b : Place) : Tokens → Option (Bool × Tokens)
  | .symbol "<" :: ts => do
    let (cap,tail) ← place ts
    guard (cap == .field b "cap")
    return (true,tail)
  | ts => (consume "!= 0" ts).map (false,·)

def parse (ts : Tokens) : Option Packet := do
  let (.field b "len",ts) ← place (← consume "if (!(" ts) | none
  let (put,ts) ← gate b ts
  let (no,ts) ← jump (← consume "))" ts)
  if put then
    if let .symbol "{" :: tail := ts then
      let .name ty :: _ := tail | none
      let ((elem,v),tail) ← C.Storage.Parser.snapshot ty (cell b true) place tail
      guard (ty == elem)
      let (yes,[]) ← jump (← consume "}" tail) | none
      return ⟨true,b,v,ty,false,yes,no⟩
  let ready := consume "memcpy(&(" ts
  let (ty,v,ts) ← operands b put ready.isSome (ready.getD ts)
  let ts ← consume (if ready.isSome then "), sizeof(" ++ ty ++ "));" else ";") ts
  let (yes,[]) ← jump ts | none
  return ⟨put,b,v,ty,ready.isSome,yes,no⟩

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
