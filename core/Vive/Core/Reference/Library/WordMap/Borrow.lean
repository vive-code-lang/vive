-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Lending
import Vive.Core.Reference.Library.Adapter.Snapshot
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply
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
def Request.hit (x : Request K) := x.table.get x.key
def Request.resident (x : Request K) := x.read ⟨x.key,x.hit.getD 0⟩

def spec (q : Query) (x : Request K) : Call :=
  let hit := x.hit.map fun v =>
    MapScan.Pair.mk (KeyForm.hash x.key) (KeyForm.stored x.key) (x.read ⟨x.key,v⟩)
  MapProbe.Borrow.call q (.reference (x.table.owner x.read)) (.reference (KeyForm.stored x.query)) hit x.policy x.mem x.work

inductive Data where | cells | query | key | value deriving DecidableEq
inductive Mark where | hash | mask | cursor | count deriving DecidableEq

/-- Separate the early miss on an empty map from probe hits and misses. -/
private def path (x : Request K) := if x.table.len = 0 then none else some x.hit.isSome
private abbrev Input (b : Option Bool) (K : Type) [KeyForm K] [DecidableEq K] [QueryKey K] := Sample (path (K:=K)) b

private theorem found (x : Input b K) : x.val.hit.isSome = b.getD false := by
  obtain ⟨r,rfl⟩ := x
  by_cases h : r.table.len = 0
  · have e : r.table.entries = [] := List.length_eq_zero_iff.mp h
    simp [path,h,Request.hit,Table.get,e]
  · simp [path,h]

private theorem empty (x : Input b K) : IR.Cmp.eq.eval x.val.table.len.toUInt64 0 = b.isNone := by
  obtain ⟨r,rfl⟩ := x
  have fit := Nat.lt_of_le_of_lt r.table.len_le r.valid.layout.fits
  apply Bool.eq_iff_iff.mpr
  simp [IR.Cmp.eval,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' fit,path]

private def env (b : Option Bool) (x : Input b K) : Env Mark Data where
  scalar
    | .hash => KeyForm.hash x.val.key | .mask => mask x.val.table.width
    | .cursor => (x.val.table.cursor x.val.key).toUInt64 | .count => x.val.table.len.toUInt64
  object
    | .key => KeyForm.stored x.val.key | .query => KeyForm.stored x.val.query
    | .value => x.val.resident | .cells => x.val.table.storage x.val.read
  policy := x.val.policy
  memory _ := x.val.mem
  units := x.val.work

private abbrev world b := World.structured (env (K:=K) b)
private def probe : Lookup Mark Data :=
  ⟨.cells,.mask,.atom .query,.atom .key,.hash,.cursor,.atom .value⟩
private theorem pick (x : Input b K) :
    x.val.hit = if b.getD false then some (x.val.hit.getD 0) else none := by
  rw [← found x]
  cases x.val.hit <;> rfl

private theorem describes (x : Input b K) : probe.Describes (world b x) (b.getD false) K := by
  refine ⟨x.val.table,x.val.query,x.val.read,x.val.invariant,Nat.le_refl _,rfl,found x,?_⟩
  unfold QueryKey.result
  change _ = #[_,_,_,_,_,x.val.hit.map _]
  rw [pick x]
  cases b.getD false <;> rfl

private abbrev Part := Payload Mark Data
private def pat (q : Query) (b : Option Bool) : Pattern Mark Part :=
  MapProbe.Borrow.pattern q (b.getD false) (.tuple [.atom .cells,.word (.ref .mask)]) (.atom .query) (.atom .key) probe.value

private theorem meaning (q : Query) (b : Option Bool) (x : Input b K) :
    (pat q b).eval (world b x)=spec q x.val := by
  unfold spec pat
  rw [pick x]
  cases q <;> cases b.getD false <;> rfl

private def reader [QueryKey.Reader K] [DecidableEq Instr] (p : Checked) (b : Option Bool) :
    Reader (world (K:=K) b) p where
  worker := probe.worker? p describes
  primitive op f m := match op with
    | .slen .. => f.indexedLength? (.ref (.atom .cells)) .count fun _ => .borrowed
    | op => structured? (env b) op f m
  compare op x y := match op,x,y with
    | .eq,.ref .count,.lit 0 => some ⟨b.isNone,empty⟩
    | _,_,_ => none

def paths [QueryKey.Reader K] [DecidableEq Instr] (q : Query) (p : Checked) : Cases (spec (K:=K) q) (Option Bool) Mark Part p :=
  ⟨[none,some false,some true],by rintro (_|(_|_)) <;> decide,path,world,pat q,meaning q,reader p⟩

open Collection.Dense.Edit
def copied? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) :=
  let c := (paths (K:=UInt64) .copy p).family.restrict (fun r => r.read = wordValue)
  let plain (b) : Snapshot.Resident (some .word) (c.world b) :=
    ⟨fun v => v matches .query | .value,fun x v h => by
      cases v
      case query => exact Snapshot.Represents.word _
      case value =>
        have same : x.val.val.read = wordValue := x.property
        change Snapshot.Represents (some .word) x.val.val.resident
        rw [Request.resident,same]
        exact Snapshot.Represents.word _
      all_goals contradiction⟩
  let frame := Raw.reframe 3 fun i slot => match i with
    | 0 => Raw.wrapper proc slot
    | 1 => slot.referent
    | _ => slot
  Format.result.adapt? frame (Snapshot.family c plain) (fun _ _ => ⟨_,rfl⟩) proc

end Vive.Core.Reference.Library.WordMap.Borrow
