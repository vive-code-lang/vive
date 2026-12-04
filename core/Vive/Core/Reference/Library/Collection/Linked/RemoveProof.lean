-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Removal
import Vive.Core.Reference.Library.Collection.Linked.Unlink

/-! The selected paths for endpoint pop and cursor removal agree
    with the same logical deletion. A successful path returns
    the original item and advances a cursor to its successor. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Removal
open Stages
def point (m : Mode) := match m with | .pop _ b => Code.side b | .cursor => Code.current
def owned (m : Mode) (im : Code.Image) (n : Scalar) := wrap m tuple im.pack (bits n)
def owner (m : Mode) := owned m Code.old Code.current
def args (m : Mode) := [some (owner m),none]
def send (m : Mode) (res : Code.Image × Scalar × Term) :=
  success (fill [owned m res.1 res.2.1,res.2.2])
def contract (m : Mode) : Contract :=
  let n := point m
  ⟨args m,.branch (.cmp .eq n 0) (refuse (args m)) (Stages.finish (Code.retire n) (send m))⟩
def ctx (r : Cursor.Point) := (Cursor.Move.mk r 0).context
def input (m : Mode) (x : Input m) := (ctx (location m x)).input
theorem target (m : Mode) (x : Input m) : evaluate (input m x) (point m)=(location m x).focus.handle := by
  cases m
  · rename_i w b
    simp only [input,location,point,Context.side,Cursor.Point.begin]
    change x.arena.end_ b=(Focus.enter b x.items).handle
    have l := located x.represents b
    rw [Focus.handle,Focus.endpoint]
    cases h : pick b x.items <;> rw [h] at l
    · exact l
    · exact l.1
  · rfl
theorem capture (m : Mode) (c : Context) (s : Code.Image) (e : Scalar) :
    value c.input (owned m s e) = wrap m Value.record (value c.input s.pack) (.word (evaluate c.input e)) := by
  cases m with
  | pop w b => cases w <;> rfl
  | cursor => exact c.cursor _ _
theorem before (m : Mode) (x : Cursor.Point) :
    value (ctx x).input (owner m)=shape m x := by
  rw [owner,capture,(Frame.original (ctx x)).pack,Context.focus]; rfl

theorem body (m : Mode) (x : Cursor.Point) (at_ : evaluate (ctx x).input (point m)=x.focus.handle) :
    (contract m).spec (ctx x).input=effect m x := by
  let c := ctx x
  change evaluate c.input _=_ at at_
  change (contract m).spec c.input=_
  rw [contract,Construction.conditional,Context.isZero,at_]
  have current : value c.input (owner m)=shape m x := before ..
  have rep := x.represented
  cases site : x.focus
  · rename_i xs
    have same : shape m x.remove=shape m x := by simp [shape,Cursor.Point.remove,site,Focus.removed,Focus.without,Focus.node]
    simp [site,Focus.node,Focus.handle,args,effect,same,interpret,current,Construction.reject,State.call]
    exact ⟨rfl,rfl,rfl⟩
  · rename_i l n k
    have active : x.focus.node=some n := by rw [site]; rfl
    rw [site] at rep at_
    change evaluate c.input (point m)=n.id at at_
    have here := Arena.position rep.chain
    obtain ⟨left,_,right⟩ := (Arena.join _ _).mp rep.chain
    have run := Frame.retire at_ here (Arena.tailFits left) (Arena.headFits right)
    change (if decide (n.id=0) then _ else _) = _
    rw [if_neg (by simpa using here.valid.1)]
    apply run.publish
    rintro ⟨table,next,item⟩ ⟨h,new,res⟩
    have result : value c.input (owned m table next)=shape m x.remove := by
      rw [capture,h.pack,new]
      simp only [shape,Cursor.Point.remove,site,Focus.removed,Focus.node,Option.elim_some,Focus.nextHandle]
      rfl
    simp [Stages.eval,send,success,Contract.spec,Contract.answer,Adapter.Diagram.eval,args,interpret,fill,current,result,
      res,effect,active,State.call]; exact ⟨rfl,rfl,rfl⟩
theorem exact (m : Mode) (x : Input m) : (contract m).spec (input m x)=spec m x :=
  body m (location m x) (target m x)
theorem complete (m : Mode) (x : Input m) : Reachable.full (spec m x) := rfl
def certify? (m : Mode) := Reachable.certify? (contract m) (input m) (spec m) (exact m) (complete m)
end Removal
end Linked

end Vive.Core.Reference.Library.Collection
