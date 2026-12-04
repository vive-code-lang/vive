-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.EditCall.Check
import Vive.Compiler.Correspondence.ResidentEdit.Caller

/-! Recover the state of a written resident operation at dispatch.
    The public header names its receiver and, for a child, its
    bounds. Its relative index precedes the ordered state operands. -/
namespace Vive.Compiler.Correspondence.Framed.EditCall
open Core Reference FrameOccupancy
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

private theorem width {c : Container} (o : Owner src w script q b places) (kind : (c.kind == .child) = b) :
    places.length = (receiver c).length := by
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

variable {p : Frame.Order.Program} {q : CheckedProc} {pc : Nat} {w : Plan} {r : Roles} {s : Slots}

theorem Called.prepare (c : Called p q pc w r) (width : s.size = q.decl.slots.length)
    (path : Frame.Order.Actual p.graph q policy start pc s log) : prepareCall s c.args [] = .ok (some (r.values s,[])) := by
  have eq := values c.supplied (available_holds (path.size.symm.trans width) path)
  change Except.ok (some ((c.args.map _).toArray,[])) = _
  rw [eq]
  rfl

theorem Called.returns (c : Called p q pc w r) (named : r.arguments[j]? = some (.reg i))
    (last : i ∉ c.args.drop (j+1)) (bound : i < s.size) (out : Slots) :
    (restoreArgs (moveArgs s c.args) c.args out)[i]? = some out[j]! := by
  obtain ⟨inside,hit⟩ := List.getElem?_eq_some_iff.mp (position c.supplied named)
  have split_ : c.args.take j ++ i :: c.args.drop (j+1) = c.args := by
    rw [←hit,←List.drop_eq_getElem_cons inside,List.take_append_drop]
  have returned := Range.restore_last_actual (moveArgs s c.args) out (c.args.take j) _ i (by rwa [moveArgs_size]) last
  simpa only [split_,List.length_take,Nat.min_eq_left (Nat.le_of_lt inside)] using returned

end Vive.Compiler.Correspondence.Framed.EditCall
