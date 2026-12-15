-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Routing
import ViveProofs.Traversal.Stores.Loop

/-! Read a worker's byte stores from the chronological scheduler
    recording. A store leaves its operand slots intact. Record the
    requested byte and the actual byte in memory after the turn. -/
namespace ViveProofs.Traversal.Stores
open Vive.Core Reference
open Vive.Compiler.Correspondence.Scheduling
open ViveProofs.Concurrency.Routing
open Scheduler (Task World Activation)
open Vive.Runtime.Service (RunOptions)

local instance : Repr ByteArray := ⟨fun bytes prec => reprPrec bytes.data prec⟩
deriving instance Repr for ByteRegion

structure Write where
  region : ByteRegion
  address : Nat
  index : Nat
  value : UInt8
  after : UInt8
  deriving DecidableEq, Repr

def write (v : ByteView) (b : UInt8) (i : Nat) : Write := ⟨v.region,v.start+i,i,b,b⟩

def expected (v : ByteView) (b : UInt8) (first next : Nat) :=
  (List.range' first (next-first)).map (write v b)

@[simp] theorem expected_self : expected v b i i = [] := by simp [expected]
@[simp] theorem expected_succ : expected v b i (i+1) = [write v b i] := by
  unfold expected
  rw [show i+1-i=1 by omega]
  rfl

theorem expected_append (f : first ≤ mid) (g : mid ≤ last) :
    expected v b first mid ++ expected v b mid last = expected v b first last := by
  unfold expected
  rw [←List.map_append]
  have eq := List.range'_append (s := first) (m := mid-first) (n := last-mid) (step := 1)
  rw [show first + 1*(mid-first) = mid by omega,show mid-first+(last-mid) = last-first by omega] at eq
  rw [eq]

def sample (out : Option Action) (frame : Option Worker) (mem : Memory) : Option Write := do
  let .op _ (.byteStore dst idx val .u8) ← out | none
  let actor ← frame
  let view ← (readByteView actor.slots dst).toOption
  let i := (← (readArg actor.slots idx).toOption).toNat
  let b ← (readArg actor.slots val).toOption
  guard (view.external && i < view.length && b ≤ 255)
  let region ← mem.regions[view.region]?
  let byte ← region.data[view.start+i]?
  return ⟨view.region,view.start+i,i,b.toUInt8,byte⟩

def reported (path : List Bool) (ev : Event Memory) : Option Write := do
  let (snap,m) ← ev.after.toOption
  sample (label path ev.action) (read path snap) m

def log (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (path : List Bool)
    (t : Task) (w : World) (ticks : List Nat) : List Write :=
  (trace (stock p cfg policy) World.memory t w ticks).events.filterMap (reported path)

theorem log_cons (ran : Scheduler.step p cfg policy tick w t = .ok (u,v)) :
    log p cfg policy path t w (tick::ticks) =
      (sample ((action tick t).bind (label path)) (read path (snapshot u)) v.memory).toList ++
        log p cfg policy path u v ticks := by
  change Scheduler.visit (stock p cfg policy tick) tick w t = _ at ran
  simp only [log,trace,ran,record,History.then]
  cases action tick t with
  | none => rfl
  | some a =>
    simp only [Option.toList,Option.bind,Except.map,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      List.filterMap_cons,reported,project,bind,Except.toOption]
    cases sample (label path a) (read path (snapshot u)) v.memory <;> rfl

private theorem lookup {m : Memory} (valid : Interleaving.valid m v) (room : i < v.length) :
    ∃ region, m.regions[v.region]? = some region ∧ region.data[v.start+i]? = some (Library.Bytes.byte m v i) := by
  obtain ⟨inside,size,_⟩ := valid
  let data := m.regions[v.region]
  have size_ : v.start + v.length ≤ data.data.size := by
    rw [getElem!_pos m.regions v.region inside] at size
    exact size
  have off : v.start + i < data.data.size := by omega
  refine ⟨data,getElem?_pos m.regions v.region inside,?_⟩
  rw [getElem?_pos data.data (v.start+i) off,Library.Bytes.byte,getElem!_pos m.regions v.region inside,
    Library.Bytes.data_read,getElem!_pos data.data (v.start+i) off]

theorem Operands.emits {a : Activation} {loop : Loop q head} (seen : Operands loop v b limit i a.frame.slots)
    (valid : Interleaving.valid m v) (room : i < limit) (held : Bound loop a.frame.slots i) :
    sample (some (.op name (.byteStore loop.dst (.reg loop.sourceIndex) loop.value .u8))) (some (worker a))
      (Library.Bytes.write m v i b) = some (write v b i) := by
  have bound := Nat.lt_of_lt_of_le room seen.covers
  have scalar := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le room (Nat.le_of_lt seen.wordBound))
  have changed : Interleaving.valid (Library.Bytes.write m v i b) v :=
    (Library.Bytes.confined valid i bound b).valid valid
  obtain ⟨_,region,byte⟩ := lookup changed bound
  rw [Library.Bytes.byte_after valid bound seen.external,if_pos rfl] at byte
  simp [sample,guard,worker,seen.source,seen.storedIndex held,seen.byte,seen.external,scalar,Library.Bytes.byte_fits,bound,region,byte,write,Except.toOption]

end ViveProofs.Traversal.Stores
