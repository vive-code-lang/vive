-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Parents.Marks
import Vive.Compiler.Correspondence.Framed.Indexed.Cells.Layout

/-! A direct cell supplying an indexed parent is either a typed
    view read or a resident loan followed by its materialization. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Parents
open Core

def primary (x : Cells.Query) (key : Surface.Token) (fields : List Surface.Token) : PathRead :=
  ⟨.root key fields none,x.coordinate.scope.names,[],rfl,x.input,x.first,x.first⟩

def Named (x : Cells.Query) (p : Frame.Order.Program) (q : CheckedProc) (l : Cells.Layout) :=
  ∃ key fs, PlacePath.parse x.owner = some (.root key fs none) ∧ Residents.Origin (primary x key fs) p q l.pc l.src

def named (x : Cells.Query) (p : Frame.Order.Program) (q : CheckedProc) (sites : Sites p q) (l : Cells.Layout) :
    Result (PLift (Named x p q l)) :=
  match h : PlacePath.parse x.owner with
  | some (.root key fs none) => do
    let src ← Residents.origin (primary x key fs) p q sites l.pc
    if home : src.val = l.src then return ⟨key,fs,h,home ▸ src.property⟩
    else throw "different enclosing storage place"
  | _ => .error "missing original storage place"

def fromView (l : Cells.Layout) (shape : ObjectShape) := Mark.mk l.pc l.dst (.view l.src l.index.value shape)
def fromLoan (l : Cells.Layout) (copy loan : Nat) := Mark.mk copy l.dst (.copy ⟨loan,⟨true,[]⟩⟩)
abbrev Carrier (l : Cells.Layout) (p : Frame.Order.Program) (q : CheckedProc) (copy loan : Nat) :=
  Residents.Held p q l.pc copy loan l.src (.cell l.index.value)

inductive Single (x : Cells.Query) (p : Frame.Order.Program) (q : CheckedProc) (l : Cells.Layout) : Mark → Prop
  | view (kind : x.kind = .view) (layout : ObjectShape.ofType p.graph.records (Views.kind q l.dst) = .ok s) :
      Single x p q l (fromView l s)
  | resident (kind : x.kind = .resident) (carrier : Carrier l p q pc loan) : Single x p q l (fromLoan l pc loan)

def single (x : Cells.Query) (p : Frame.Order.Program) (q : CheckedProc) (sites : Sites p q) (l : Cells.Layout) :
    Result {m // Single x p q l m} :=
  match kind : x.kind with
  | .view =>
    match layout : ObjectShape.ofType p.graph.records (Views.kind q l.dst) with
    | .ok s => .ok ⟨fromView l s,.view kind layout⟩
    | .error e => .error e
  | .resident => do
    let some (.step (.borrowCell loan ..) ..) := p.read l.pc | throw "missing enclosing cell loan"
    let pc ← Capture.lookup p.script x.published
    let held ← Residents.hold p q sites l.pc pc loan l.src (.cell l.index.value)
    return ⟨fromLoan l pc loan,.resident kind held.down⟩
  | .descriptor => .error "a byte descriptor cannot enclose a typed cell"

abbrev Captures (src : Mark) (p : Frame.Order.Program) (q : CheckedProc) (l : Cells.Layout) :=
  Supplies src p q l.src l.index.first l.pc

abbrev MemberOf (src : Mark) (p : Frame.Order.Program) (q : CheckedProc) (f : Field) :=
  Supplies src p q f.copy.src f.pc f.pc

end Vive.Compiler.Correspondence.Framed.Indexed.Parents
