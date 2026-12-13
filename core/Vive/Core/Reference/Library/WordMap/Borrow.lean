-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Lookup
import Vive.Core.Reference.Library.Adapter.Cases

/-! A valid table fixes the placement of distinct word keys. Its physical
    buckets may hold any value associated with each pair. -/
namespace Vive.Core.Reference.Library.WordMap.Borrow
open Adapter

structure Request where
  table : Table
  valid : table.Valid
  read : Pair → Value
  key : UInt64
  policy : RunPolicy
  mem : Memory

def Request.hit (x : Request) := x.table.get x.key
def Request.resident (x : Request) := x.read ⟨x.key,x.hit.getD 0⟩
def Request.view (x : Request) := Value.reference (x.table.owner x.read)

inductive Query where | has | get | pair

def spec (q : Query) (x : Request) : Call :=
  let key := some (Value.reference (.word x.key))
  let args := #[some x.view,key,none]
  let make (a : Slots) (ok : Bool) (result : Slots) : Call :=
    ⟨a,x.mem,x.policy,x.table.depth x.key,ok,result,x.mem⟩
  let found := x.hit.isSome
  let val := x.hit.map fun v => Value.reference (x.read ⟨x.key,v⟩)
  match q with
  | .has => make args true #[some x.view,key,word (if found then 1 else 0)]
  | .get => make args found #[some x.view,key,val]
  | .pair => make (args.push none) found #[some x.view,key,if found then key else none,val]

inductive Mark where | key | hash | mask | cursor deriving DecidableEq
private def found (x : Request) := x.hit.isSome
private abbrev Input (b) := Sample found b
private def env (b : Bool) (x : Input b) : Env Mark Bool where
  scalar
    | .key => x.val.key | .hash => digest x.val.key | .mask => mask x.val.table.width
    | .cursor => (x.val.table.cursor x.val.key).toUInt64
  object value := if value then x.val.resident else x.val.table.storage x.val.read
  policy := x.val.policy
  memory _ := x.val.mem
  units := x.val.table.depth x.val.key

private abbrev world b := World.structured (env b)
private def probe : Lookup Mark Bool := ⟨false,.mask,.key,.hash,.cursor,.atom true⟩
private theorem pick (x : Input b) :
    x.val.hit = if b then some (x.val.hit.getD 0) else none := by
  have h : x.val.hit.isSome=b := x.property
  cases b <;> cases e : x.val.hit <;> simp_all

private theorem describes (x : Input b) : probe.Describes (world b x) b := by
  refine ⟨x.val.table,x.val.key,x.val.read,x.val.valid,Nat.le_refl _,rfl,x.property,?_⟩
  unfold Candidate.result
  change _ = #[_,_,_,_,_,x.val.hit.map _]
  rw [pick x]
  cases b <;> rfl

private abbrev Part := Payload Mark Bool
private def pat (q : Query) (b : Bool) : Pattern Mark Part :=
  let view := Symbol.object (.ref (.tuple [.atom false,.word (.ref .mask)]))
  let key := Symbol.object (.ref (.word (.ref .key)))
  let args := #[view,key,.vacant]
  let val := if b then .object (.ref (.atom true)) else Symbol.vacant
  match q with
  | .has => ⟨args,true,#[view,key,.word (.lit (if b then 1 else 0))],0⟩
  | .get => ⟨args,b,#[view,key,val],0⟩
  | .pair => ⟨args.push .vacant,b,#[view,key,if b then key else .vacant,val],0⟩

private theorem meaning (q : Query) (b : Bool) (x : Input b) :
    (pat q b).eval (world b x)=spec q x.val := by
  unfold spec
  rw [pick x]
  cases q <;> cases b <;> rfl

def paths [DecidableEq Instr] (q : Query) (p : Checked) : Cases (spec q) Bool Mark Part p :=
  ⟨[false,true],by decide,found,world,pat q,meaning q,fun b =>
    {worker:= probe.worker? p describes, primitive:=structured? (env b)}⟩

def certify? [DecidableEq Instr] (q : Query) (p : Checked) (proc : CheckedProc) := (paths q p).certify? proc

end Vive.Core.Reference.Library.WordMap.Borrow
