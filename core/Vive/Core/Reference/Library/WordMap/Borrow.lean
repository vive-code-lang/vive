-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Lookup
import Vive.Core.Reference.Library.MapProbe.Borrow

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

abbrev Query := MapProbe.Borrow.Query
def Request.contents (x : Request) (words : Bool) := if words then wordValue else x.read
def Request.hit (x : Request) := x.table.get x.key
def Request.resident (x : Request) := x.read ⟨x.key,x.hit.getD 0⟩
def Request.view (x : Request) (q : Query) := Value.reference (x.table.owner (x.contents (q==.copy)))

def spec (q : Query) (x : Request) : Call :=
  let hit := x.hit.map fun v => (Pair.mk x.key v).fields (x.contents (q==.copy))
  MapProbe.Borrow.call q (x.view q) (.reference (.word x.key)) hit x.policy x.mem (x.table.depth x.key)

inductive Mark where | key | value | hash | mask | cursor deriving DecidableEq
private def found (x : Request) := x.hit.isSome
private abbrev Input (b) := Sample found b
private def env (q : Query) (b : Bool) (x : Input b) : Env Mark Bool where
  scalar
    | .key => x.val.key | .hash => digest x.val.key | .mask => mask x.val.table.width
    | .value => x.val.hit.getD 0
    | .cursor => (x.val.table.cursor x.val.key).toUInt64
  object value := if value then x.val.resident else x.val.table.storage (x.val.contents (q==.copy))
  policy := x.val.policy
  memory _ := x.val.mem
  units := x.val.table.depth x.val.key

private abbrev world q b := World.structured (env q b)
private def probe (q : Query) : Lookup Mark Bool :=
  ⟨false,.mask,.key,.hash,.cursor,if q=.copy then .word (.ref .value) else .atom true⟩
private theorem pick (x : Input b) :
    x.val.hit = if b then some (x.val.hit.getD 0) else none := by
  have h : x.val.hit.isSome=b := x.property
  cases b <;> cases e : x.val.hit <;> simp_all

private theorem describes (q : Query) (x : Input b) : (probe q).Describes (world q b x) b := by
  refine ⟨x.val.table,x.val.key,x.val.contents (q==.copy),x.val.valid,Nat.le_refl _,rfl,x.property,?_⟩
  unfold Candidate.result
  change _ = #[_,_,_,_,_,x.val.hit.map _]
  rw [pick x]
  cases q <;> cases b <;> rfl

private abbrev Part := Payload Mark Bool
private def pat (q : Query) (b : Bool) : Pattern Mark Part :=
  let key := Payload.word (.ref Mark.key)
  MapProbe.Borrow.pattern q b (.tuple [.atom false,.word (.ref .mask)]) key key (probe q).value

private theorem meaning (q : Query) (b : Bool) (x : Input b) :
    (pat q b).eval (world q b x)=spec q x.val := by
  unfold spec
  rw [pick x]
  cases q <;> cases b <;> rfl

def paths [DecidableEq Instr] (q : Query) (p : Checked) : Cases (spec q) Bool Mark Part p :=
  ⟨[false,true],by decide,found,world q,pat q,meaning q,fun b =>
    {worker:= (probe q).worker? p (describes q), primitive:=structured? (env q b)}⟩

def certify? [DecidableEq Instr] (q : Query) (p : Checked) (proc : CheckedProc) := (paths q p).certify? proc

end Vive.Core.Reference.Library.WordMap.Borrow
