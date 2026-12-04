-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Chain
import Vive.Core.Reference.Library.Collection.Linked.Binding

/-! For a represented sequence, each borrowed endpoint and each
    iterator step observes its logical resident. A step preserves
    the representation of the remaining segment. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
open Adapter (Diagram)
namespace Context
variable (r : Context) {a : Scalar}
theorem create : Code.create.spec r.input=begin r.toState := rfl
theorem size : Code.size.spec r.input=Linked.size r.toState r.iter r.iter.left.toNat := by
  unfold Linked.size; simp; rfl
theorem read (r : Context) (a : Scalar) (o : Option Node)
    (h : reached r.arena (evaluate r.input a) o)
    (some_ : Term → Tree α) (none_ : Tree α) :
    (Code.read a some_ none_).eval (Question.test r.input) = match o with
      | none => none_.eval (Question.test r.input)
      | some _ => (some_ (Sequence.loan Code.rows (a-1))).eval (Question.test r.input) := by
  simp only [Code.read,Diagram.eval,isZero,Laws.has,decide_eq_true_eq]
  cases o
  · change evaluate r.input a=0 at h; simp [h]
  · obtain ⟨_,v,cell⟩ := h; simp [resident r v.1,cell,v.1]
theorem loan (r : Context) (h : reached r.arena (evaluate r.input n) (.some x)) :
    value r.input (Sequence.loan Code.rows (n-1))=x.item.reference := by
  simp [resident r h.2.1.1,h.2.2]
theorem end_ (rev : Bool) (h : r.arena.Represents xs) :
    (Code.item rev).spec r.input=approach r.toState (pick rev xs) := by
  have pos : reached r.arena (evaluate r.input (Code.side rev)) (pick rev xs) := by rw [side]; exact located h rev
  rw [Code.item,Laws.read]
  cases found : pick rev xs <;> rw [found] at pos <;> rw [read r _ _ pos]
  · rfl
  · simp [yes,Diagram.eval,loan r pos]; rfl
theorem step (rev : Bool) (h : Iter.Covers r.arena xs r.iter) :
    (Code.step rev).spec r.input=action r.toState r.iter (Iter.shift r.arena r.iter rev) (pick rev xs) := by
  obtain ⟨obs,_⟩ := moves h rev
  cases found : pick rev xs
  · rw [found] at obs
    change r.iter.left=0 at obs
    simp only [Code.step,Contract.spec,Contract.answer,Diagram.eval,isZero,ix,obs,decide_true,↓reduceIte,Iter.shift]
    rfl
  · rename_i n
    rw [found] at obs
    obtain ⟨live,valid,at_,resident,near⟩ := obs
    have handle : evaluate r.input (Code.slot rev)=n.id := by rw [slot_,at_]
    have nz : Linked.valid (evaluate r.input (Code.slot rev)) := by rw [handle]; exact valid
    have cell : reached r.arena (evaluate r.input (Code.slot rev)) (.some n) := by rw [handle]; exact ⟨rfl,valid,resident⟩
    simp only [Code.step,Contract.spec,Contract.answer,Diagram.eval,isZero,ix,live,decide_false,Bool.false_eq_true,↓reduceIte,
      bounded r nz,handle,near,read r _ _ cell,success]
    simp [interpret,Code.args,fill,loan r cell,moved,Context.near r nz,Iter.shift,live,action,State.call]; exact ⟨rfl,rfl,rfl⟩
end Context

structure Full extends State where
  items : List Node
  represents : arena.Represents items
structure Window extends State where
  token : Iter
  items : List Node
  valid : Iter.Covers arena items token
def start (r : Full) : Window := ⟨r.toState,Iter.start r.arena,r.items,initial r.represents⟩
def Window.next (r : Window) (b : Bool) : Window :=
  ⟨r.toState,Iter.shift r.arena r.token b,rest b r.items,(moves r.valid b).2⟩
def Full.input (r : Full) := (r.toState.bind).input
def Window.input (r : Window) := (r.toState.bind r.token).input
def Full.start (r : Full) := begin r.toState
def Full.endpoint (b : Bool) (r : Full) := approach r.toState (pick b r.items)
def Window.item (r : Window) (b : Bool) := pick b r.items
def Window.step (b : Bool) (r : Window) := action r.toState r.token (r.next b).token (r.item b)
def Window.size (r : Window) := Linked.size r.toState r.token r.items.length
theorem creation (r : Full) : Code.create.spec r.input = r.start := Context.create _
theorem loan (b : Bool) (r : Full) : (Code.item b).spec r.input = r.endpoint b := Context.end_ _ b r.represents
theorem transfer (b : Bool) (r : Window) : (Code.step b).spec r.input = r.step b := Context.step _ b r.valid
theorem remaining (r : Window) : Code.size.spec r.input = r.size := by
  rw [Window.size,←r.valid.size]; exact Context.size _
end Linked

end Vive.Core.Reference.Library.Collection
