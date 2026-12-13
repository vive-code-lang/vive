-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.CellSyntax
import Vive.Compiler.Correspondence.Framed.Indexed.Inputs
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Origin

/-! The carrier is ready before the subscript. For a snapshot,
    its value at the lookup is the one held before the subscript. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Cells
open Core

structure Layout where
  first : Nat
  src : Nat
  dst : Nat
  index : Windows.Snapshot

abbrev Layout.pc (l : Layout) := l.index.ready

def Layout.captured (l : Layout) : Frame.Lifetime := ⟨.reg l.src,.reg l.src,l.index.first,l.pc⟩

def Layout.phases (l : Layout) : Frame.Order.Phases :=
  ⟨[⟨l.first,l.index.first⟩,⟨l.index.first,l.pc⟩],l.pc⟩

def Query.direct? (q : Query) : Option String :=
  match q.owner with
  | .name key => some (q.coordinate.scope.names.place key.text)
  | _ => none

/-- A named child occupies two bounds slots. Its cell loan reads the
    shared slice opened from those bounds after evaluating the index. -/
def Query.carrier (x : Query) (p : Frame.Order.Program) (q : CheckedProc) : Result Arg := do
  let some w := p.script.childBounds? q.decl x.input | Capture.operand p.script x.input
  let pc ← Capture.lookup p.script x.coordinate.ready
  return .reg (← Residents.childSlot p pc w)

structure Prepared (x : Query) (p : Frame.Order.Program) (q : CheckedProc) (l : Layout) : Prop where
  first : Capture.lookup p.script x.first = .ok l.first
  root : x.carrier p q = .ok (.reg l.src)
  direct : x.direct?.all (· == x.input)
  output : Capture.operand p.script x.output = .ok (.reg l.dst)
  index : x.coordinate.Known p.script l.index
  order : l.phases.Valid p
  fixed : x.snapshot → l.captured.Available p q

def layout (x : Query) (checks : Frame.Lifetime.Checks p q) : Result {l // Prepared x p q l} :=
  match a : Capture.lookup p.script x.first, b : x.carrier p q,
      c : Capture.operand p.script x.output, d : x.coordinate.resolve p.script with
  | .ok start,.ok (.reg src),.ok (.reg dst),.ok index =>
    let l := Layout.mk start src dst index
    letI := checks.phases
    letI := checks.available
    if time : l.phases.Valid p then
      if held : x.snapshot → l.captured.Available p q then
        if written : x.direct?.all (· == x.input) ∧ x.coordinate.direct?.all (· == x.coordinate.value) then
          .ok ⟨l,a,b,written.1,c,⟨d,written.2⟩,time,held⟩
        else .error "a lookup has a different receiver or subscript"
      else .error "an inner subscript may alter the captured enclosing value"
    else .error "a cell lookup may skip or repeat an operand"
  | _,_,_,_ => .error "missing receiver, result or subscript"

end Vive.Compiler.Correspondence.Framed.Indexed.Cells
