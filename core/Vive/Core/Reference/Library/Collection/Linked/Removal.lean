-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Pointer
import Vive.Core.Reference.Library.Collection.Linked.Cursor

/-! A logical deletion removes the focus and adopts its former
    successor, or the sentinel when it was last. The two endpoint
    pops are instances at the initial front or back focus. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Focus
def without : Focus → Focus
  | .off xs => .off xs
  | .on l _ [] => .off l.reverse
  | .on l _ (x::xs) => .on l x xs
@[simp] theorem deleted (l n k) : (Focus.on l n k).without.items=l.reverse++k := by cases k <;> simp [without,items]
@[simp] theorem nextHandle (l n k) : (Focus.on l n k).without.handle=first k := by cases k <;> rfl
def removed (a : Arena) (f : Focus) := f.node.elim a a.release
theorem after {a : Arena} {f : Focus} (h : a.Represents f.items) : (f.removed a).Represents f.without.items := by
  cases f
  · exact h
  · rw [deleted]; exact Arena.remove h
theorem pop (xs : List Node) (back : Bool) : (enter back xs).without.items=rest back xs := by
  cases back
  · cases xs with
    | nil => rfl
    | cons n ns => exact deleted [] n ns
  · simp only [enter,rest,orient,↓reduceIte]
    cases h : xs.reverse
    · have nil_ : xs=[] := by simpa using h
      subst xs; rfl
    · rfl
end Focus
def Cursor.Point.remove (r : Cursor.Point) : Cursor.Point :=
  ⟨{r.toState with arena:=r.focus.removed r.arena},r.focus.without,Focus.after r.represented⟩
def Cursor.Point.begin (r : Full) (b : Bool) : Cursor.Point :=
  ⟨r.toState,Focus.enter b r.items,by simpa using r.represents⟩
def Cursor.Point.whole (r : Cursor.Point) : Full := ⟨r.toState,r.focus.items,r.represented⟩
def Full.pop (r : Full) (back : Bool) := (Cursor.Point.begin r back).remove.whole
@[simp] theorem Full.pop_items (r : Full) (b) : (r.pop b).items=rest b r.items := Focus.pop ..
@[simp] theorem Full.pop_arena (r : Full) (b) : (r.pop b).arena=(pick b r.items).elim r.arena r.arena.release := by
  unfold pop; change ((Focus.enter b r.items).node.elim r.arena r.arena.release)=_; rw [Focus.endpoint]
namespace Removal
inductive Mode where
  | pop (wrapped back : Bool)
  | cursor
def Input : Mode → Type | .pop .. => Full | .cursor => Cursor.Point
def location : (m : Mode) → Input m → Cursor.Point
  | .pop _ b,x => Cursor.Point.begin x b | .cursor,r => r
def wrap (s : Mode) (pack : List α → α) (items focus : α) := match s with
  | .pop false _ => items | .pop true _ => pack [items] | .cursor => pack [items,focus]
def shape (s : Mode) (r : Cursor.Point) := wrap s Value.record r.arena.pack (.word r.focus.handle)
def effect (s : Mode) (r : Cursor.Point) :=
  let o := r.focus.node
  r.toState.call #[some (shape s r),none] o.isSome #[some (shape s r.remove),o.map Node.item]
def spec (s : Mode) (r : Input s) := effect s (location s r)
end Removal
end Linked

end Vive.Core.Reference.Library.Collection
