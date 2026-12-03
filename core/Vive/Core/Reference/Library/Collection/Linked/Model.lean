-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Model

/-! The list retains sparse resident values and two link words for
    each handle. Zero is the sentinel. Handles count slots from one. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
abbrev limit := 2^63-1
abbrev Link := UInt64
def slot (h : Link) := h.toNat-1
def addr (h : Link) (back : Bool) := slot h*2+(if back then 0 else 1)
def valid (h : Link) := h≠0 ∧ h.toNat ≤ limit

structure Node where
  id : Link
  item : Value
def first (xs : List Node) (fallback := (0 : Link)) := ((xs.head?).map Node.id).getD fallback
def last (xs : List Node) (fallback := (0 : Link)) := first xs.reverse fallback
def endpoint (xs : List Node) (back : Bool) := if back then last xs else first xs

structure Arena where
  rows : Array (Option Value)
  id : Nat
  links : Array UInt64
  front : Link
  back : Link
  top : Link
  vacant : Link
namespace Arena
def cap (a : Arena) := a.rows.size
def count (a : Arena) := Store.count a.rows
def pack (a : Arena) := Value.record [.indexed a.count a.rows,.owner a.id a.links,.word a.front,.word a.back,.word a.top,.word a.vacant]
def loan (a : Arena) := a.pack.reference
def end_ (a : Arena) (back : Bool) := if back then a.back else a.front
def cell (a : Arena) (h : Link) := if h=0 then none else a.rows[slot h]?.join
def near (a : Arena) (h : Link) (back : Bool) := a.links[addr h back]?
structure At (a : Arena) (prev : Link) (n : Node) (next : Link) : Prop where
  valid : Linked.valid n.id
  item : a.cell n.id=some n.item
  before : a.near n.id true=some prev
  after : a.near n.id false=some next
def chain (a : Arena) (prev : Link) (nodes : List Node) (next : Link) : Prop :=
  match nodes with
  | [] => True
  | n::ns => a.At prev n (first ns next) ∧ a.chain n.id ns next
structure Represents (a : Arena) (nodes : List Node) : Prop where
  front : a.front=first nodes
  back : a.back=last nodes
  distinct : (nodes.map Node.id).Nodup
  chain : a.chain 0 nodes 0
  count : a.count=nodes.length
  bounded : nodes.length≤limit
end Arena

structure Iter where
  front : Link
  back : Link
  left : UInt64
  deriving DecidableEq
namespace Iter
def start (a : Arena) := Iter.mk a.front a.back a.count.toUInt64
def pack (i : Iter) := Value.record [.word i.front,.word i.back,.word i.left]
def end_ (i : Iter) (back : Bool) := if back then i.back else i.front
def advance (i : Iter) (back : Bool) (n : Link) : Iter :=
  ⟨if back then i.front else n,if back then n else i.back,i.left-1⟩
structure Covers (a : Arena) (xs : List Node) (i : Iter) : Prop where
  chain : ∃ prev next, a.chain prev xs next
  front : xs≠[] → i.front=first xs
  back : xs≠[] → i.back=last xs
  size : i.left.toNat=xs.length
end Iter

structure State where
  arena : Arena
  policy : RunPolicy := {}
  mem : Memory := {}
def State.call (x : State) (args : Slots) (ok : Bool) (out : Slots) : Adapter.Call :=
  ⟨args,x.mem,x.policy,0,ok,out,x.mem⟩
def begin (x : State) : Adapter.Call :=
  let a := some x.arena.loan
  x.call #[a,none] true #[a,some (Iter.start x.arena).pack]
def action (x : State) (prev out : Iter) (item : Option Node) : Adapter.Call :=
  let a := some x.arena.loan
  x.call #[a,some prev.pack,none] item.isSome #[a,some out.pack,item.map (·.item.reference)]
def approach (x : State) (item : Option Node) : Adapter.Call :=
  let a := some x.arena.loan
  x.call #[a,none] item.isSome #[a,item.map (·.item.reference)]
def size (x : State) (i : Iter) (n : Nat) : Adapter.Call :=
  let a := some x.arena.loan
  let k := some i.pack
  x.call #[a,k,none] true #[a,k,word n.toUInt64]
end Linked

end Vive.Core.Reference.Library.Collection
