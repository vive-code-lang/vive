-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Cursor
import Vive.Core.Reference.Library.Collection.Laws.Construction.Model

/-! A retained cursor stays in the same arena as it moves between
    neighbors. Its borrowed current item corresponds to the focus
    of the logical zipper, with failure at a sentinel. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
open Adapter (Diagram)
namespace Code
def way := arg "reverse"
def cur := cursor list current
def enter : Contract :=
  let out (b : Bool) := success [none,bits way,cursor list (side b)]
  ⟨[list,bits way,none],.branch (.cmp .eq way 0) (out false) (out true)⟩
def leave := Handle.transfer cur list
def params := fill [cur,bits way]
def skip := refuse params
def tryMove (b : Bool) : Tree Outcome :=
  let next := near current b
  let out := fill [cursor list next,bits way]
  .branch (.fits links (address current b) 1) (.branch (.cmp .eq next 0) (refuse out) (success out)) skip
def move : Contract := ⟨params,.branch (.cmp .eq current 0) skip (.branch (.cmp .eq way 0) (tryMove false) (tryMove true))⟩
end Code
namespace Cursor
private theorem side (r : Start) (b : Bool) : r.arena.end_ b=(Focus.enter b r.items).handle := by
  have p := located r.represents b
  unfold Focus.handle
  rw [Focus.endpoint]
  cases h : pick b r.items <;> rw [h] at p
  · exact p
  · exact p.1
theorem enter_eq (r : Start) : Code.enter.spec r.input=enter r := by
  let c : Context := {r.toState.bind with arg:=r.side}
  have rev : Question.test r.input (.cmp .eq Code.way 0) = !(reverse r.side) := by
    rw [show r.input=c.input by rfl,Context.isZero]; change decide (r.side=0)=_; simp [reverse]
  have terms (b : Bool) : value r.input (Code.cursor Code.list (Code.side b))=cursor r.arena (Focus.enter b r.items) := by
    unfold cursor; rw [←side]; cases b <;> rfl
  simp only [Code.enter,Contract.spec,Contract.answer,Diagram.eval,rev,enter,Start.point,Point.value]
  cases reverse r.side <;> simp [Diagram.eval,success,interpret,terms] <;> rfl
theorem leave_eq (r : Point) : Code.leave.spec r.input=leave r := rfl
theorem peek_eq (r : Point) : Code.cursorItem.spec r.input=peek r := by
  let c := (Move.mk r 0).context
  have pos : reached c.arena (evaluate c.input Code.current) r.focus.node := Focus.member r.focus r.represented
  change Code.cursorItem.spec c.input=_
  rw [Code.cursorItem,Laws.read,peek]
  cases h : r.focus.node <;> rw [h] at pos <;> rw [Context.read c _ _ pos]
  · rfl
  · simp [yes,Diagram.eval,Context.loan c pos]; rfl

private def test (r : Move) (t : Tree Outcome) := (Contract.mk Code.params t).spec r.input
private theorem way (r : Move) : Question.test r.input (.cmp .eq Code.way 0) = !(reverse r.side) := by
  rw [Move.input,Context.isZero]; change decide (r.side=0)=_; simp [reverse]
private theorem term (r : Move) (n : Scalar) :
    value r.input (Code.cursor Code.list n) = Value.record [r.arena.pack,.word (evaluate r.input n)] := by
  change Value.record [_,value r.input (bits n)] = _; rw [Laws.evalBits]; rfl
private theorem move_eq (r : Move) (live : valid r.focus.handle)
    (near : r.arena.near r.focus.handle (reverse r.side)=some r.next.focus.handle) :
    test r (Code.tryMove (reverse r.side))=step r := by
  let b := reverse r.side
  let n := Code.near Code.current b
  have val : valid (evaluate r.input Code.current) := live
  have address : Question.test r.input (.fits Code.links (Code.address Code.current b) 1) := by
    rw [Move.input,Context.bounded _ val]
    change (r.arena.near r.focus.handle (reverse r.side)).isSome
    rw [near]; rfl
  have value_ : evaluate r.input n = r.next.focus.handle := by
    rw [Move.input,Context.near _ val]
    change (r.arena.near r.focus.handle (reverse r.side)).getD 0=_
    rw [near]; rfl
  have zero : Question.test r.input (.cmp .eq n 0) = !(r.next.focus.node.isSome) := by
    rw [Move.input,Context.isZero,←Move.input,value_,Focus.active _ r.next.represented]; simp
  have next : value r.input (Code.cursor Code.list n)=r.next.value := by rw [term,value_]; rfl
  unfold n b at zero next
  unfold b at address
  simp only [step,test,Code.tryMove,Contract.spec,Contract.answer,Diagram.eval,address,zero,↓reduceIte]
  cases r.next.focus.node.isSome <;> simp [refuse,success,Diagram.eval,fill,interpret,next] <;> rfl
theorem step_eq (r : Move) : Code.move.spec r.input=step r := by
  have q : Question.test r.input (.cmp .eq Code.current 0)=decide (r.focus.handle=0) := Context.isZero ..
  rw [Code.move,Construction.conditional,q]
  have p := r.represented
  cases focus : r.focus with
  | off xs =>
    have z : r.next.focus=r.focus := by simp [Move.next,focus,Focus.step,Focus.items]
    simp only [focus,Focus.handle,Focus.node,Option.map_none,Option.getD_none,decide_true,↓reduceIte]
    unfold step Point.value
    rw [z]
    have h : r.focus.node.isSome=false := by rw [focus]; rfl
    rw [h]; rfl
  | on l x k =>
    rw [focus] at p
    have nz : valid r.focus.handle := by rw [focus]; exact (Focus.present p).valid
    have mv := move_eq r nz (by simp only [Move.next,focus]; exact Focus.follows _ p)
    rw [←focus]
    simp only [nz.1,decide_false,Bool.false_eq_true,↓reduceIte,Construction.conditional,way]
    cases v : reverse r.side <;> rw [v] at mv <;> exact mv
end Cursor
end Linked

end Vive.Core.Reference.Library.Collection
