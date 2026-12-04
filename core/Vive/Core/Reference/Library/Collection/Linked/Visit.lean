-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Slot
import Vive.Core.Reference.Library.Collection.Linked.Cursor

/-! A visit holds the source arena with exactly one vacancy.
    Settlement transfers an arbitrary incoming value to that
    position, retaining the links and both neighboring handles. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
def point (a : Arena) (h : Link) := Value.record [a.pack,.word h]
def visit (a : Arena) (n : Node) := point (a.erase n) n.id
def owner (parent : Value) (i : Iter) := Value.record [parent,.word i.front,.word i.back,.word i.left]
def token (w : Window) := owner w.arena.pack w.token
def caught (a : Arena) (n : Node) (i : Iter) := owner (visit a n) i

namespace Visit
structure Return extends State where
  node : Node
  resident : Resident arena node
  value : Value
def Return.context (r : Return) (token : Iter) :=
  {r.toState.bind token with arena:=r.arena.erase r.node,node:=r.node.id,incoming:=r.value}
def Return.input (r : Return) := (r.context ⟨0,0,0⟩).input
def Return.after (r : Return) := r.arena.fill r.node r.value
def Return.args (r : Return) (owner : Value) := #[some owner,some r.value,none]
def Return.call (r : Return) (owner out : Value) :=
  r.toState.call (r.args owner) true #[none,none,some out]

def cursor (r : Return) := r.call (visit r.arena r.node) (point r.after r.node.id)
def extract (r : Return) :=
  let next := (r.arena.near r.node.id false).getD 0
  r.call (visit r.arena r.node) (.record [point r.after next])
def pull (x : State) (from_ : Value) (item : Option Node) (f : Node → Value) :=
  let args := #[some from_,none,none]
  let out := match item with | none => args | some n => #[none,some (f n),some n.item]
  x.call args item.isSome out
def inspect (scan : Bool) (r : Cursor.Point) :=
  let src := if scan then Value.record [r.value] else r.value
  pull r.toState src r.focus.node (visit r.arena)

structure Settling extends Return where
  token : Iter
def Settling.input (r : Settling) := (r.context r.token).input
def put (r : Settling) := r.call (caught r.arena r.node r.token) (owner r.after.pack r.token)
def create (x : Full) := x.toState.call #[some x.arena.pack,none] true #[none,some (token (start x))]
def close (x : Window) := x.toState.call #[some (token x),none] true #[none,some x.arena.pack]
def left (x : Window) :=
  let i := some (token x).reference
  x.toState.call #[i,none] true #[i,word x.items.length.toUInt64]
def take (back : Bool) (x : Window) :=
  pull x.toState (token x) (x.item back) (fun n => caught x.arena n (x.next back).token)
end Visit
end Linked

end Vive.Core.Reference.Library.Collection
