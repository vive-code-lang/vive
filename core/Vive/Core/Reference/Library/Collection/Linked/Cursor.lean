-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Laws

/-! The cursor splits the logical sequence into a reversed prefix,
    a focused node and a suffix. Moving off either end yields
    a persistent exhausted position. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
inductive Focus where
  | off (items : List Node)
  | on (before : List Node) (node : Node) (after : List Node)

variable {a : Arena}
namespace Focus
def items : Focus → List Node
  | .off xs => xs
  | .on l n k => l.reverse ++ n::k
def node : Focus → Option Node
  | .off _ => none | .on _ n _ => some n
def handle (f : Focus) := (f.node.map Node.id).getD 0
def enter (b : Bool) (xs : List Node) := match orient b xs with
  | [] => Focus.off xs
  | n::ns => if b then .on ns n [] else .on [] n ns
@[simp] theorem starts (b : Bool) (xs : List Node) : (enter b xs).items=xs := by
  unfold enter orient
  cases b
  · cases xs <;> rfl
  · simp only [↓reduceIte]
    cases eq : xs.reverse
    · rfl
    · rename_i h t; change t.reverse ++ [h]=xs
      rw [←List.reverse_cons,←eq,List.reverse_reverse]
@[simp] theorem endpoint (b : Bool) (xs : List Node) : (enter b xs).node = pick b xs := by
  unfold pick enter; cases orient b xs <;> cases b <;> rfl

def step (f : Focus) (b : Bool) : Focus :=
  match b,f with
  | false,.on l x (y::k) => .on (x::l) y k
  | true,.on (y::l) x k => .on l y (x::k)
  | _,_ => .off f.items
@[simp] theorem retains (f : Focus) (b : Bool) : (f.step b).items=f.items := by
  cases f with
  | off => cases b <;> rfl
  | on l x k => cases b <;> cases l <;> cases k <;> simp [step,items]
theorem direction (l k : List Node) (x : Node) (b : Bool) :
    ((Focus.on l x k).step b).handle=if b then first l else first k := by
  cases b <;> cases l <;> cases k <;> rfl
theorem present (h : a.Represents (Focus.on l n k).items) : a.At (first l) n (first k) := by
  have at_ := ((Arena.join l.reverse (n::k)).mp h.chain).2.1
  simpa [last] using at_
theorem member (f : Focus) (h : a.Represents f.items) : reached a f.handle f.node := by
  cases f with
  | off => rfl
  | on l x k =>
    have z := present h
    exact ⟨rfl,z.valid,z.item⟩
theorem active (f : Focus) (h : a.Represents f.items) : f.node.isSome = decide (f.handle≠0) := by
  cases f with
  | off => rfl
  | on l x k =>
    change true=decide (x.id≠0); simp [(present h).valid.1]
theorem follows (b : Bool) (h : a.Represents (Focus.on l n k).items) :
    a.near n.id b=some (((Focus.on l n k).step b).handle) := by
  rw [direction]; cases b
  · exact (present h).after
  · exact (present h).before
end Focus

def cursor (a : Arena) (f : Focus) := Value.record [a.pack,.word f.handle]
def reverse (arg : UInt64) := decide (arg≠0)
namespace Cursor
structure Start extends Full where
  side : UInt64
structure Point extends State where
  focus : Focus
  represented : arena.Represents focus.items
structure Move extends Point where
  side : UInt64
def Start.point (x : Start) : Point :=
  ⟨x.toState,Focus.enter (reverse x.side) x.items,by simpa using x.represents⟩
def Move.next (r : Move) : Point := ⟨r.toState,r.focus.step (reverse r.side),by simpa using r.represented⟩
def Start.input (r : Start) := ({r.toState.bind with arg:=r.side}:Context).input
def Move.context (r : Move) := {r.toState.bind with arg:=r.side,node:=r.focus.handle}
def Move.input (r : Move) := r.context.input
def Point.input (r : Point) := (Move.mk r 0).input
def Point.value (r : Point) := cursor r.arena r.focus
def enter (r : Start) := r.toState.call #[some r.arena.pack,word r.side,none] true #[none,word r.side,some r.point.value]
def leave (r : Point) := r.toState.call #[some r.value,none] true #[none,some r.arena.pack]
def peek (r : Point) :=
  let cur := some r.value.reference
  r.toState.call #[cur,none] r.focus.node.isSome #[cur,r.focus.node.map (·.item.reference)]
def step (r : Move) := r.toState.call #[some r.toPoint.value,word r.side] r.next.focus.node.isSome #[some r.next.value,word r.side]
end Cursor
end Linked

end Vive.Core.Reference.Library.Collection
