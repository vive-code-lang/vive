-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.PairCall.Check

/-! Separate the actual receiver and relative coordinates from
    the remaining worker inputs at a paired grant. -/
namespace Vive.Compiler.Correspondence.Framed.PairCall
open Core Reference
open EditCall (Roles)
open CallOperands (operand)

def prefix_ (r : Roles) (x : SlicePair.Input) := if r.child then
    [x.owner,Reference.Value.word x.child.first,Reference.Value.word x.child.count]
  else [x.owner]

def bounds (w : Plan) (x : SlicePair.Input) :=
  match w.mode with | .split => [x.a] | .ranges => [x.a,x.b,x.c,x.d] | .window => [x.a,x.b]

structure Presents (w : Plan) (r : Roles) (s : Slots) (x : SlicePair.Input) (n : Nat) : Prop where
  receiver : r.receiver.map (fun i => s[i]!) = (prefix_ r x).map some
  operands : (r.pos::r.state).map (operand s) =
    (bounds w x).map (fun v => some (.word v)) ++ (List.range n).map x.state

private theorem header (w : Plan) (r : Roles) (x : SlicePair.Input) :
    some x.owner :: (x.header (w.kind r)).map (fun v => some (.word v)) =
      (prefix_ r x).map some ++ (bounds w x).map (fun v => some (.word v)) := by
  cases h : w.mode <;> cases o : r.child <;> simp [Plan.kind,SlicePair.Input.header,SlicePair.Kind.splitAt,SlicePair.Kind.child,SlicePair.Kind.single,h,o,prefix_,bounds]

private theorem size {b : Bool} (named : EditCall.Owner src plan p q b places) :
    places.length = if b then 3 else 1 := by cases named <;> rfl

theorem presents {w : Plan} {r : Roles} {x : SlicePair.Input} (origin : Resolved src w p q r)
    (args : r.values s = x.args (w.kind r) n) : Presents w r s x n := by
  have row := congrArg Array.toList args
  simp only [Roles.values,Roles.arguments,List.map_append,List.map_map,SlicePair.Input.args,SlicePair.frame,header,List.append_assoc,List.toList_toArray] at row
  obtain ⟨a,b⟩ := List.append_inj row (by
    simp only [List.length_map,size origin.receiver,prefix_]
    split <;> rfl)
  exact ⟨a,b⟩

theorem Presents.split {w : Plan} {r : Roles} (p : Presents w r s x n) (form : w.mode = .split) :
    operand s r.pos = some (.word x.a) ∧ r.state.map (operand s) = (List.range n).map x.state := by
  simpa [bounds,form] using p.operands

theorem Presents.window {w : Plan} {r : Roles} (p : Presents w r s x n) (form : w.mode = .window) :
    operand s r.pos = some (.word x.a) ∧ r.state.map (operand s) =
      some (.word x.b) :: (List.range n).map x.state := by
  simpa [bounds,form] using p.operands

theorem Presents.ranges {w : Plan} {r : Roles} (p : Presents w r s x n) (form : w.mode = .ranges) :
    operand s r.pos = some (.word x.a) ∧ r.state.map (operand s) =
      [some (.word x.b),some (.word x.c),some (.word x.d)] ++ (List.range n).map x.state := by
  simpa [bounds,form] using p.operands

end Vive.Compiler.Correspondence.Framed.PairCall
