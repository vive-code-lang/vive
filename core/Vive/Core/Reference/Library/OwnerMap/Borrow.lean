-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerMap.Probe
import Vive.Core.Reference.Library.MapProbe.Borrow

/-! The symbolic path distinguishes the query from the stored key,
    even when they have equal contents. -/
namespace Vive.Core.Reference.Library.OwnerMap.Borrow
open Adapter
open MapProbe.Borrow (Query)

structure Request where
  table : Table
  valid : table.Valid
  read : Pair → Value
  key : OwnerKey.Key
  policy : RunPolicy
  mem : Memory
def Request.contents (x : Request) (q : Query) := if q=.copy then wordValue else x.read
def Request.hit (x : Request) := (x.table.search x.key).get
def Request.resident (x : Request) := x.hit.getD ⟨x.key,0⟩
def spec (q : Query) (x : Request) : Call :=
  let read := x.contents q
  MapProbe.Borrow.call q (.reference (x.table.owner read)) x.key.view (x.hit.map (Pair.fields read))
    x.policy x.mem (x.table.work x.key)

inductive W where | mask | hash | cursor | value deriving DecidableEq
inductive V where | cells | query | key | value deriving DecidableEq
private def found (x : Request) := x.hit.isSome
private abbrev Input (b) := Sample found b
private def env (q : Query) (b : Bool) (x : Input b) : Env W V where
  scalar
    | .mask => WordMap.mask x.val.table.width | .hash => x.val.key.hash
    | .cursor => (x.val.table.search x.val.key).cursor.toUInt64
    | .value => x.val.resident.value
  object
    | .cells => x.val.table.storage (x.val.contents q) | .query => x.val.key.owner
    | .key => x.val.resident.key.owner | .value => x.val.read x.val.resident
  policy := x.val.policy
  memory _ := x.val.mem
  units := x.val.table.work x.val.key

private abbrev world q b := World.structured (env q b)
private abbrev Part := Payload W V
private def value (q : Query) : Part := if q=.copy then .word (.ref .value) else .atom .value
private theorem pick (x : Input b) : x.val.hit=if b then some x.val.resident else none := by
  have h : x.val.hit.isSome=b := x.property
  cases b <;> cases e : x.val.hit <;> simp_all [Request.resident]

private def args : Structured W V :=
  #[.object (.ref (.atom .cells)),.word (.ref .mask),.object (.ref (.atom .query)),.vacant,.vacant,.vacant]
private def out (q : Query) (b : Bool) : Structured W V :=
  let pair := Payload.tuple [.word (.ref .hash),.atom .key,value q]
  #[.object (.ref (.atom .cells)),.word (.ref .mask),.object (.ref (.atom .query)),
    .word (.ref .hash),.word (.ref .cursor),if b then .object (.ref pair) else .vacant]

private theorem output (q : Query) (x : Input b) :
    (world q b x).slots (out q b)=Probe.result (x.val.contents q) x.val.table x.val.key := by
  unfold Probe.result MapProbe.Query.result
  change _ = #[_,_,_,_,_,(x.val.hit.map _).map _]
  rw [pick x]
  cases b with
  | false => rfl
  | true =>
    have h : x.val.hit=some x.val.resident := pick x
    have yes : (x.val.table.search x.val.key).accepts x.val.resident := List.find?_some h
    have eq : x.val.resident.key.hash=x.val.key.hash := OwnerKey.Key.same_hash yes
    change _ = #[_,_,_,_,_,some (Value.reference (.record
      [.word x.val.resident.key.hash,x.val.resident.key.owner,x.val.contents q x.val.resident]))]
    rw [eq]
    cases q <;> rfl

private def worker [DecidableEq Instr] (q : Query) (b : Bool) (p : Checked) : Summarize (world q b) p :=
  fun proc f m => do
    if h : f=args then
      let c ← Probe.certify? p proc
      return ⟨b,out q b,m,c.cost,false,fun x => by
        have run_ := c.probe (policy:=x.val.policy) (m:=x.val.mem) x.val.valid x.val.key (x.val.contents q)
        rw [show (x.val.table.search x.val.key).get.isSome=b from x.property] at run_
        simp only [entry,h,output]
        exact run_,by intro z;contradiction⟩
    none

private def pat (q : Query) (b : Bool) : Pattern W Part :=
  MapProbe.Borrow.pattern q b (.tuple [.atom .cells,.word (.ref .mask)]) (.atom .query) (.atom .key) (value q)
private theorem meaning (q : Query) (b : Bool) (x : Input b) :
    (pat q b).eval (world q b x)=spec q x.val := by
  unfold spec
  rw [pick x]
  cases q <;> cases b <;> rfl

def paths [DecidableEq Instr] (q : Query) (p : Checked) : Cases (spec q) Bool W Part p :=
  ⟨[false,true],by decide,found,world q,pat q,meaning q,fun b =>
    {worker:=worker q b p,primitive:=structured? (env q b)}⟩
def certify? [DecidableEq Instr] (q : Query) (p : Checked) (proc : CheckedProc) := (paths q p).certify? proc
end Vive.Core.Reference.Library.OwnerMap.Borrow
