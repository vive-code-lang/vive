-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Check
import Vive.Compiler.Correspondence.Framed.Indexed.Views.Check

/-! The final instruction that produces a materialized enclosing
    value. Its output remains live throughout a later subscript. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Parents
open Core

inductive Writer where
  | copy (field : Residents.Copy)
  | view (slot : Nat) (index : Arg) (shape : ObjectShape)

def Writer.op (dst : Nat) : Writer → Op
  | .copy c => c.op dst
  | .view src i shape => .object (.read dst src i shape)

def Writer.edge (lo hi n : Nat) : Writer → Bool
  | .copy _ => true
  | .view .. => decide (n ≤ lo ∨ hi < n)

structure Mark where
  pc : Nat
  dst : Nat
  writer : Writer

def Mark.op (m : Mark) := m.writer.op m.dst
def Mark.resident (r : Residents.Request) := Mark.mk r.stop r.dst (.copy r.copy)
def Mark.view (r : Views.Request) := Mark.mk r.stop r.dst (.view r.last.slot r.last.key.arg r.target)

structure Supplies (src : Mark) (p : Frame.Order.Program) (q : CheckedProc) (dst first last : Nat) : Prop where
  slot : src.dst = dst
  earlier : src.pc < first
  held : Operations.Held p q src.pc last src.dst src.op (fun n => src.writer.edge src.pc last n)

def supply (m : Mark) (p : Frame.Order.Program) (q : CheckedProc) (table : Sites p q) (dst first last : Nat) :
    Result (PLift (Supplies m p q dst first last)) := do
  if place : m.dst = dst ∧ m.pc < first then
    let held ← Operations.hold p q table m.pc last m.dst m.op (fun n => m.writer.edge m.pc last n)
    return ⟨place.1,place.2,held.down⟩
  else throw "the enclosing value is unavailable before the subscript"

structure Field where
  pc : Nat
  dst : Nat
  copy : Residents.Copy

def Field.mark (f : Field) := Mark.mk f.pc f.dst (.copy f.copy)

structure Field.Located (x : Fields.Query) (p : Frame.Order.Program) (q : CheckedProc) (f : Field) : Prop where
  location : Capture.lookup p.script x.ready = .ok f.pc
  input : Capture.operand p.script x.input = .ok (.reg f.copy.src)
  output : Capture.operand p.script x.output = .ok (.reg f.dst)
  width : f.dst < q.decl.slots.length
  path : FieldProjection.resolve p.graph.records q.decl.layoutSite (Views.kind q f.copy.src) x.names = .ok (f.copy.path,Views.kind q f.dst)
  read : Operations.Enabled p q f.pc f.mark.op

def locateField (x : Fields.Query) (p : Frame.Order.Program) (q : CheckedProc) (table : Sites p q) :
    Result {f // Field.Located x p q f} :=
  match pos : Capture.lookup p.script x.ready, a : Capture.operand p.script x.input, b : Capture.operand p.script x.output with
  | .ok pc,.ok (.reg src),.ok (.reg dst) =>
    match member : FieldProjection.resolve p.graph.records q.decl.layoutSite (Views.kind q src) x.names with
    | .ok (path,ty) => do
      if leaf : ty = Views.kind q dst ∧ dst < q.decl.slots.length then
        let f := Field.mk pc dst ⟨src,path⟩
        let op ← Operations.check p q table pc f.mark.op
        return ⟨f,pos,a,b,leaf.2,by rwa [leaf.1] at member,op.down⟩
      else throw "different materialized member type"
    | .error e => .error e
  | _,_,_ => .error "missing materialized member"

end Vive.Compiler.Correspondence.Framed.Indexed.Parents
