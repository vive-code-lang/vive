-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.EditCall.Check
import Vive.Compiler.Correspondence.ResidentEdit.Caller

/-! Recover the state of a written resident operation at dispatch.
    The public header names its receiver and, for a child, its
    bounds. Its relative index precedes the ordered state operands. -/
namespace Vive.Compiler.Correspondence.Framed.EditCall
open Core Reference FrameOccupancy
open CallOperands (operand)
open ResidentEdit (Input Container)

def receiver (c : Container) : List (Option Reference.Value) := match c with
  | .child _ _ start count => [c.value, Reference.Value.word start,Reference.Value.word count]
  | _ => [c.value]

structure Presents (r : Roles) (s : Slots) (x : Input) (n : Nat) : Prop where
  owner : r.receiver.map (fun i => s[i]!) = receiver x.owner
  index : operand s r.pos = some (.word x.index)
  state : r.state.map (operand s) = (List.range n).map x.state

theorem Presents.length (h : Presents r s x n) : r.state.length = n := by
  simpa using congrArg List.length h.state

private theorem width {c : Container} {ids : List Nat} (o : Owner src w script q b ids)
    (kind : (c.kind == .child) = b) : ids.length = (receiver c).length := by
  cases o <;> cases c <;> first | rfl | contradiction

private theorem splitHeader (c : Container) (i : UInt64) : c.header c.value i = receiver c ++ [some (.word i)] := by
  cases c <;> rfl

theorem presents {r : Roles} {x : Input} (named : Owner src w script q r.child r.receiver)
    (form : (x.owner.kind == .child) = r.child) (ready : r.values s = x.args n) : Presents r s x n := by
  have row := congrArg Array.toList ready
  simp only [Roles.values,Roles.arguments,List.map_append,List.map_map,List.map_cons,Input.args,
    ResidentEdit.frame,splitHeader,List.append_assoc,List.singleton_append,List.toList_toArray] at row
  obtain ⟨root,rest⟩ := List.append_inj row (by simpa using width named form)
  obtain ⟨idx,state⟩ := List.cons.inj rest
  exact ⟨root,idx,state⟩

end Vive.Compiler.Correspondence.Framed.EditCall
