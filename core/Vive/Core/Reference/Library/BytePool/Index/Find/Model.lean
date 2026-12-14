-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Index.Model
import Vive.Core.Reference.Library.BytePool.Digest.Read
import Vive.Core.Reference.Library.MapProbe.Borrow

namespace Vive.Core.Reference.Library.BytePool.Index.Find
open Machine Adapter

def units (cached : Bool) (x : Request) :=
  x.probe.search.depth + if cached then 0 else Digest.count x.r

def args (table cached : Bool) (x : Request) (answer : Option Value) : Slots :=
  let index := some (.reference x.probe.owner : Value)
  let owner := some (.reference (.record [x.probe.owner,x.pool.record]) : Value)
  let raw := word x.key.raw
  match table,cached with
  | false,false => #[index,x.probe.policy,x.probe.view,answer]
  | false,true => #[index,x.probe.policy,x.probe.view,raw,answer]
  | true,false => #[owner,x.probe.view,answer]
  | true,true => #[owner,x.probe.view,raw,answer]

def found (x : Request) := x.result.isSome
def spec (table cached : Bool) (x : Request) : Call :=
  let value := if table then x.payload.map Value.reference else x.result.map Value.word
  ⟨args table cached x none,x.r.mem,x.r.policy,units cached x,found x,args table cached x value,x.r.mem⟩

abbrev Input := Sample found
def id_ (x : Request) := x.result.getD 0
def item (x : Request) := ((x.ordinal (id_ x)).row).getD ⟨0,0,.word 0⟩

theorem pick (x : Input b) : x.val.result=if b then some (id_ x.val) else none := by
  have h : x.val.result.isSome=b := x.property
  unfold id_;cases e:x.val.result <;>simp_all

theorem resident (x : Input true) : (x.val.ordinal (id_ x.val)).row=some (item x.val) := by
  obtain ⟨e,h,_⟩ := x.val.row (pick x)
  unfold item;rw [h];rfl

theorem payload (x : Input b) : x.val.payload=if b then some (item x.val).payload else none := by
  unfold Request.payload;rw [pick x];cases b
  · rfl
  · change ((x.val.ordinal (id_ x.val)).row).map Entry.payload=_
    rw [resident];rfl

inductive Mark where | mask | raw | hash | cursor | ordinal | offset | size deriving DecidableEq
inductive Data where | cells | query | arena | rows | value deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Slot := Symbol Mark Part

def env (cached b : Bool) (x : Input b) : Env Mark Data where
  scalar
    | .mask => WordMap.mask x.val.t.width
    | .raw => x.val.key.raw
    | .hash => WordMap.KeyForm.hash x.val.key
    | .cursor => x.val.probe.search.cursor.toUInt64
    | .ordinal => id_ x.val
    | .offset => (item x.val).start
    | .size => (item x.val).size
  object
    | .cells => x.val.probe.storage
    | .query => .byteView x.val.r.view
    | .arena => x.val.pool.data
    | .rows => x.val.pool.rows
    | .value => (item x.val).payload
  policy := x.val.r.policy
  memory _ := x.val.r.mem
  units := units cached x.val

abbrev world (cached b : Bool) := World.structured (env cached b)
def loan (x : Part) : Slot := .object (.ref x)
def scalar (v : Mark) : Slot := .word (.ref v)
def pool : Part := .tuple [.atom .arena,.atom .rows]
def bytes : Slot := .object (.atom .query)

def pattern (table cached b : Bool) : Pattern Mark Part :=
  let index := Payload.tuple [.atom .cells,.word (.ref .mask)]
  let owner := loan (.tuple [index,pool])
  let head := if table then #[owner,bytes] else #[loan index,loan pool,bytes]
  let head := if cached then head.push (scalar .raw) else head
  let value := if table then loan (.atom .value) else scalar .ordinal
  {args:=head.push .vacant,ok:=b,out:=head.push (if b then value else .vacant)}

theorem meaning (t cached b : Bool) (x : Input b) :
    (pattern t cached b).eval (world cached b x)=spec t cached x.val := by
  unfold spec;rw [x.property,payload,pick];cases b <;>cases t <;>cases cached <;>rfl

end Vive.Core.Reference.Library.BytePool.Index.Find
