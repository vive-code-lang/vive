-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Invocation
import Vive.Core.Typing.Objects
import Vive.Core.Reference.Library.Adapter.Reader

/-! A resident callback receives the selected element and the state
    following the index. On either ordinary exit its returned element
    becomes the new resident. A child uses a relative position. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core Reference

inductive Kind where
  | buffer
  | child
  | sparse
  | array (count : Nat)
  | view (shape : ObjectShape)
  | cell
  deriving DecidableEq

inductive Container where
  | buffer (capacity : Nat) (cells : Array Value)
  | child (capacity : Nat) (cells : Array Value) (first count : UInt64)
  | sparse (count : Nat) (cells : Array (Option Value))
  | array (items : List Value)
  | view (shape : ObjectShape) (data : ByteView)
  | cell (item : Value)

namespace Container

def kind : Container → Kind
  | .buffer .. => .buffer
  | .child .. => .child
  | .sparse .. => .sparse
  | .array xs => .array xs.length
  | .view shape _ => .view shape
  | .cell .. => .cell

def value : Container → Value
  | .buffer cap cells | .child cap cells .. => .buffer cap cells
  | .sparse n cells => .indexed n cells
  | .array vs => .record vs
  | .view _ v => .byteView v
  | .cell v => .buffer 1 #[v]

def first : Container → UInt64 | .child _ _ i _ => i | _ => 0
def count : Container → UInt64
  | .child _ _ _ n => n
  | .buffer _ vs => vs.size.toUInt64
  | .cell _ => 1
  | _ => 0
def table : Container → Nat × Array Value
  | .buffer cap vs | .child cap vs .. => (cap,vs)
  | .cell v => (1,#[v])
  | _ => (0,#[])

def at_ (c : Container) (i : UInt64) := c.first.toNat + i.toNat

def load (c : Container) (i : UInt64) (m : Memory) := match c with
  | .buffer _ vs => vs[i.toNat]?
  | .child _ vs start size => if i < size then vs[start.toNat+i.toNat]? else none
  | .sparse _ vs => vs[i.toNat]?.join
  | .array vs => vs[i.toNat]?
  | .cell v => if i = 0 then some v else none
  | .view fmt v => if i.toNat < v.length then
      readObject fmt m.regions[v.region]! (v.start+i.toNat*fmt.layout.size)
    else none

def put (c : Container) (i : UInt64) (v : Value) := match c with
  | .buffer cap vs => Value.buffer cap (vs.setIfInBounds i.toNat v)
  | .child cap vs first _ => .buffer cap (vs.setIfInBounds (first.toNat+i.toNat) v)
  | .sparse n vs => .indexed n (vs.setIfInBounds i.toNat v)
  | .array vs => .record (vs.set i.toNat v)
  | .view _ b => .byteView b
  | .cell old => .buffer 1 #[if i = 0 then v else old]

def write (c : Container) (i : UInt64) (item : Value) (m : Memory) : Memory := match c with
  | .view fmt v =>
    let bytes := writeObject fmt m.regions[v.region]! (v.start+i.toNat*fmt.layout.size) item
    {m with regions := v.region.set m.regions bytes}
  | _ => m

def after (c : Container) (i : UInt64) (item : Value) (m : Memory) : Memory := match c with
  | .view .. => release item (c.write i item m)
  | _ => m

def Well : Container → Prop
  | .buffer _ vs => vs.size < UInt64.size
  | .child _ vs start size => vs.size < UInt64.size ∧ start.toNat+size.toNat ≤ vs.size
  | .view _ v => v.external
  | .sparse n vs => ∀ i : Nat, vs[i]?.join.isSome = true → 0 < n
  | _ => True

def header (c : Container) (value : Value) (i : UInt64) : List (Option Value) := match c with
  | .child _ _ lo n => [value,Value.word lo,Value.word n,Value.word i]
  | _ => [value,Value.word i]

end Container

abbrev Fields := Nat → Option Value

structure Input where
  owner : Container
  index : UInt64
  state : Fields
  policy : RunPolicy
  mem : Memory

structure Answer where
  item : Value
  state : Fields
  mem : Memory

def frame (head : List (Option Value)) (n : Nat) (state : Fields) := (head ++ (List.range n).map state).toArray

def Input.args (x : Input) (n : Nat) := frame (x.owner.header x.owner.value x.index) n x.state
def Input.read (x : Input) := x.owner.load x.index x.mem
def Input.arg (x : Input) (n : Nat) (v : Value) := frame [v] n x.state

def Answer.args (y : Answer) (n : Nat) := frame [y.item] n y.state
def Answer.owner (y : Answer) (x : Input) := x.owner.put x.index y.item
def Answer.out (y : Answer) (x : Input) (n : Nat) := frame (x.owner.header (y.owner x) x.index) n y.state
def Answer.final (y : Answer) (x : Input) := x.owner.after x.index y.item y.mem

end Vive.Compiler.Correspondence.ResidentEdit
