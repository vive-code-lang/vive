-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Compiler.Correspondence.Framed.Indexed.Cells.Layout
import Vive.Compiler.Correspondence.Framed.Indexed.Code
import Vive.Compiler.Correspondence.Framed.Indexed.Approach

/-! Locate a typed read and, for a resident, the following copy
    from the selected cell before releasing its loan. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Cells
open Surface.Frame (ElementKind)
open Core Reference
open FrameOccupancy

inductive Method where
  | resident (loan : Nat)
  | descriptor
  | view (s : ObjectShape)

def Method.kind : Method → ElementKind
  | .resident _ => .resident
  | .descriptor => .descriptor
  | .view _ => .view

def Method.start (key : Layout) (i : Arg) : Method → Op
  | .resident loan => .borrowCell loan key.src i
  | .descriptor => .host (.get key.dst key.src i)
  | .view shape => .object (.read key.dst key.src i shape)

def clone (dst loan : Nat) : Op := .scalar dst (.project loan ⟨true,[]⟩)

def named (rs : List Record) (q : CheckedProc) (l : Layout) : Method → Prop
  | .view shape => (ObjectShape.ofType rs (Views.kind q l.dst)).toOption = some shape
  | _ => True

instance : Decidable (named rs q l mode) := by cases mode <;> unfold named <;> infer_instance

def operation? (q : CheckedProc) (pc : Nat) := match q.code[pc]? with
  | some (.step op ..) => some op
  | _ => none

structure CopySite where
  pc : Nat
  ended : List Nat
  steps : Nat

/-- On a successful resident lookup, loans needed only by the
    refusal handler can end before the cell is copied. -/
def Method.copySite (how : Method) (q : CheckedProc) (y : Nat) : CopySite :=
  match how, q.code[y]? with
  | .resident _, some (.step (.endLoans ids) next _) => ⟨next,ids,1⟩
  | _, _ => ⟨y,[],0⟩

def copies (q : CheckedProc) (l : Layout) (y : Nat) : Method → Prop
  | .resident loan =>
    let at_ := (Method.resident loan).copySite q y
    loan < q.decl.slots.length ∧ loan ∉ at_.ended ∧ operation? q at_.pc = some (clone l.dst loan)
  | _ => True

instance : Decidable (copies q l y mode) := by cases mode <;> unfold copies <;> infer_instance

structure Command where
  method : Method
  arg : Arg
  yes : Nat
  no : Nat

def Command.op (c : Command) (l : Layout) := c.method.start l c.arg
def Command.instruction (c : Command) (l : Layout) : Instr := .step (c.op l) c.yes c.no

def read? : Option Instr → Option Command
  | some (.step (.borrowCell dst _ i) y n) => some ⟨.resident dst,i,y,n⟩
  | some (.step (.host (.get _ _ i)) y n) => some ⟨.descriptor,i,y,n⟩
  | some (.step (.object (.read _ _ i s)) y n) => some ⟨.view s,i,y,n⟩
  | _ => none

structure Code (kind : ElementKind) (g : Checked) (q : CheckedProc) (l : Layout) (pc : Nat) (c : Command) : Prop where
  method : c.method.kind = kind
  shape : named g.records q l c.method
  step : q.code[pc]? = some (c.instruction l)
  input : Views.Same q pc l.index.value c.arg
  ready : Runnable g q pc (c.op l) (states g q)
  copy : copies q l c.yes c.method
  bound : l.dst < q.decl.slots.length

private def probe (p : Frame.Order.Program) (q : CheckedProc) (table : Sites p q) (l : Layout) (kind : ElementKind) (pc : Nat) :
    Result (PLift (∃ c, Code kind p.graph q l pc c)) :=
  letI := Views.same table.pcs.homes pc
  do
    let some op := read? q.code[pc]? | throw s!"missing indexed read at {pc}"
    if form : op.method.kind = kind ∧ named p.graph.records q l op.method then
      if site : q.code[pc]? = some (op.instruction l) ∧ Views.Same q pc l.index.value op.arg then
        if uses : Runnable p.graph q pc (op.op l) table.states then
          if get : copies q l op.yes op.method ∧ l.dst < q.decl.slots.length then
            return ⟨op,form.1,form.2,site.1,site.2,table.flow ▸ uses,get.1,get.2⟩
          else throw s!"different cell result at {pc}"
        else throw s!"an operand of the indexed read is unavailable at {pc}"
      else throw s!"different cell or coordinate at {pc}"
    else throw s!"changed the lookup kind at {pc}"

def Query.Valid (x : Query) (p : Frame.Order.Program) (q : CheckedProc) :=
  ∃ l, Prepared x p q l ∧ ∀ pc, Frame.Order.Reached p q l.pc pc →
    Approach p q l.pc (fun j => ∃ c, Code x.kind p.graph q l j c) pc

private def check (p : Frame.Order.Program) (q : CheckedProc) (x : Query) (table : Sites p q) :
    Result (PLift (x.Valid p q)) := do
  let l ← layout x table.checks
  let one := approach p q table l.val.pc _ (probe p q table l.val x.kind) q.code.size
  let all ← table.each l.val.pc _ one
  return ⟨l.val,l.property,all.down⟩

def all (table : Sites p q) :
    (qs : List Query) → Result (PLift (∀ site ∈ qs, site.Valid p q)) :=
  Certification.all fun x => (check p q x table).mapError fun e => s!"{x.input}: {e}"

end Vive.Compiler.Correspondence.Framed.Indexed.Cells
