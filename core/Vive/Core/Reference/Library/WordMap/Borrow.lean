-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Lookup
import Vive.Core.Reference.Library.MapProbe.Borrow

/-! A query resolves to the complete resident key on a hit. Its physical
    buckets may hold any value associated with each pair. -/
namespace Vive.Core.Reference.Library.WordMap.Borrow
open Adapter

structure Request (K : Type := UInt64) [KeyForm K] [DecidableEq K] [QueryKey K] where
  table : Table K
  invariant : QueryKey.valid table
  read : Pair K → Value
  query : K
  policy : RunPolicy
  mem : Memory

variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

def Request.key (x : Request K) := QueryKey.selected x.table x.query
theorem Request.valid (x : Request K) : x.table.Valid := QueryKey.full x.invariant
def Request.work (x : Request K) := QueryKey.work x.table x.query
def Request.bound (x : Request K) := max x.work x.table.width

theorem Request.word_bound (x : Request) : x.bound=x.table.width :=
  Nat.max_eq_right (x.table.depth_le _)

abbrev Query := MapProbe.Borrow.Query
def Request.contents (x : Request K) (words : Bool) := if words then wordValue else x.read
def Request.hit (x : Request K) := x.table.get x.key
def Request.resident (x : Request K) := x.read ⟨x.key,x.hit.getD 0⟩
def Request.view (x : Request K) (q : Query) := Value.reference (x.table.owner (x.contents (q==.copy)))

def spec (q : Query) (x : Request K) : Call :=
  let hit := x.hit.map fun v =>
    MapScan.Pair.mk (KeyForm.hash x.key) (KeyForm.stored x.key) (x.contents (q==.copy) ⟨x.key,v⟩)
  MapProbe.Borrow.call q (x.view q) (.reference (KeyForm.stored x.query)) hit x.policy x.mem x.work

inductive Data where | cells | query | key | value deriving DecidableEq
inductive Mark where | value | hash | mask | cursor deriving DecidableEq
private def found (x : Request K) := x.hit.isSome
private abbrev Input (b : Bool) (K : Type) [KeyForm K] [DecidableEq K] [QueryKey K] := Sample (found (K:=K)) b
private def env (q : Query) (b : Bool) (x : Input b K) : Env Mark Data where
  scalar
    | .hash => KeyForm.hash x.val.key | .mask => mask x.val.table.width
    | .value => x.val.hit.getD 0
    | .cursor => (x.val.table.cursor x.val.key).toUInt64
  object
    | .key => KeyForm.stored x.val.key | .query => KeyForm.stored x.val.query
    | .value => x.val.resident | .cells => x.val.table.storage (x.val.contents (q==.copy))
  policy := x.val.policy
  memory _ := x.val.mem
  units := x.val.work

private abbrev world q b := World.structured (env (K:=K) q b)
private def probe (q : Query) : Lookup Mark Data :=
  ⟨.cells,.mask,.atom .query,.atom .key,.hash,.cursor,if q=.copy then .word (.ref .value) else .atom .value⟩
private theorem pick (x : Input b K) :
    x.val.hit = if b then some (x.val.hit.getD 0) else none := by
  have h : x.val.hit.isSome=b := x.property
  cases b <;> cases e : x.val.hit <;> simp_all

private theorem describes (q : Query) (x : Input b K) : (probe q).Describes (world q b x) b K := by
  refine ⟨x.val.table,x.val.query,x.val.contents (q==.copy),x.val.invariant,Nat.le_refl _,rfl,x.property,?_⟩
  unfold QueryKey.result
  change _ = #[_,_,_,_,_,x.val.hit.map _]
  rw [pick x]
  cases q <;> cases b <;> rfl

private abbrev Part := Payload Mark Data
private def pat (q : Query) (b : Bool) : Pattern Mark Part :=
  MapProbe.Borrow.pattern q b (.tuple [.atom .cells,.word (.ref .mask)]) (.atom .query) (.atom .key) (probe q).value

private theorem meaning (q : Query) (b : Bool) (x : Input b K) :
    (pat q b).eval (world q b x)=spec q x.val := by
  unfold spec
  rw [pick x]
  cases q <;> cases b <;> rfl

def paths [QueryKey.Reader K] [DecidableEq Instr] (q : Query) (p : Checked) : Cases (spec (K:=K) q) Bool Mark Part p :=
  ⟨[false,true],by decide,found,world q,pat q,meaning q,fun b =>
    {worker:= (probe q).worker? p (describes q), primitive:=structured? (env q b)}⟩

def certify? [QueryKey.Reader K] [DecidableEq Instr] (q : Query) (p : Checked) (proc : CheckedProc) := (paths (K:=K) q p).certify? proc

end Vive.Core.Reference.Library.WordMap.Borrow
