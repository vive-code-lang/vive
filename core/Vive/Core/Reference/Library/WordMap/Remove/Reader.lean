-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Lookup
import Vive.Core.Reference.Library.WordMap.Remove.Model
import Vive.Core.Reference.Library.WordMap.Remove.Close.Kernel

/-! Follow the selected deletion adapters through lookup, taking one
    resident, and closing the resulting vacancy before repacking the owner. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Remove

open Adapter

structure Sample (found : Bool) where
  table : Table
  valid : table.Valid
  key : UInt64
  value : UInt64
  lookup : table.get key = if found then some value else none
  policy : RunPolicy
  mem : Memory

def Sample.of (t : Table) (v : t.Valid) (k : UInt64) (policy : RunPolicy) (mem : Memory) : Sample (t.get k).isSome :=
  ⟨t,v,k,(t.get k).getD 0,by cases t.get k <;> rfl,policy,mem⟩

def Sample.pos (x : Sample s) := x.table.cursor x.key
def Sample.item (x : Sample s) := Pair.mk x.key x.value
def Sample.taken (x : Sample s) := x.table.put x.pos none
def Sample.repaired (x : Sample s) := erased x.table x.pos

theorem Sample.hit (x : Sample true) : x.table.at? x.pos = some x.item := by
  rw [pos,x.valid.terminal,x.lookup]; rfl

inductive Mark where | key | value | hash | mask | pos | next
  deriving DecidableEq
inductive Store where | before | taken | repaired
  deriving DecidableEq
abbrev Part := Payload Mark Store
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark Store

def values (x : Sample s) : Env Mark Store where
  scalar
    | .key => x.key | .value => x.value
    | .hash => digest x.key | .mask => mask x.table.width
    | .pos => x.pos.toUInt64 | .next => x.repaired.hole.toUInt64
  object
    | .before => x.table.storage
    | .taken => x.taken.storage
    | .repaired => x.repaired.table.storage
  policy := x.policy
  memory _ := x.mem
  units := x.table.width
abbrev env (x : Sample s) := (values x).structured

def reg (v : Mark) : Slot := .word (.ref v)
def lit (n : UInt64) : Slot := .word (.lit n)
def field (r : Mark) : Part := .word (.ref r)
def owner (storage : Store) : Part := .tuple [.atom storage,field .mask]
def map (found : Bool) : Slot := .object (owner (if found then .repaired else .before))
def bucket : Part := .tuple [field .hash,field .key,field .value]

theorem physical (x : Sample s) : (env x).value (map s) = some (result x.table x.key).owner := by
  have w := (guarantee x.valid x.key).width
  unfold Table.owner
  rw [w,result,x.lookup]
  cases s <;> rfl

def keyRef : Slot := .object (.ref (field .key))
private def view : Slot := .object (.ref (owner .before))
private def call : Frame := #[view,keyRef,.vacant,.vacant]
private def returns (s : Bool) : Frame := if s then #[view,keyRef,reg .pos,.object (.ref bucket)] else call

private theorem fields (x : Sample s) : (env x).slots (returns s) = Lookup.result x.table x.key .borrowed := by
  unfold Lookup.result
  rw [x.lookup]
  cases s <;> rfl

private def lookup (c : Lookup.Certificate p proc .borrowed) : Summary (env (s := s)) p (entry env proc call) m :=
  ⟨s,returns s,m,c.cost,false,fun x => by
    have call_ := (c.probes x.table x.valid x.key x.policy x.mem).extend (c.cost.mono (x.table.depth_le _))
    have ok : (x.table.get x.key).isSome = s := by rw [x.lookup]; cases s <;> rfl
    rw [ok,←fields x] at call_
    exact call_,by intro h; contradiction⟩

private def hole : Frame := #[.object (.atom .taken),reg .mask,reg .pos]
private def complete : Frame := #[.object (.atom .repaired),reg .mask,reg .next]

private theorem close_input (x : Sample true) : (env x).slots hole = Close.args x.taken x.pos := by
  unfold Close.args
  rw [show x.taken.width = x.table.width from Table.put_width ..]; rfl

private theorem close_output (x : Sample true) : (env x).slots complete = Close.result x.repaired := by
  unfold Close.result Close.args
  rw [show x.repaired.table.width = x.table.width from (corrected x.valid x.hit).layout]; rfl

private def close (c : Close.Certificate p proc) : Summary (env (s := true)) p (entry env proc hole) m :=
  ⟨true,complete,m,⟨1,20⟩,false,fun x => by
    obtain ⟨b,chain⟩ := start x.valid x.hit
    have done := c.repairs (policy := x.policy) (m := x.mem) chain
    rw [Table.put_width,Nat.add_comm] at done
    simp only [entry,close_input,close_output]
    exact done,by intro h; contradiction⟩

private def worker? [DecidableEq Instr] (p : Checked) (found : Bool) : Summarize (env (s := found)) p :=
  fun proc args _ => do
    if h : args = call then return h ▸ lookup (← Lookup.certify? p proc .borrowed)
    if hit : found = true then
      if h : args = hole then return hit ▸ h ▸ close (← Close.certify? p proc)
    none

private theorem take {f : Frame} (x : Sample true) (a : f.object? store = some (.atom .before)) (j : f.number? i = some (.ref .pos)) :
    runOp policy ((env x).slots f) mem (.stake store i dst) =
      .ok ⟨true,(env x).slots ((f.set! store (.object (.atom .taken))).set! dst (.object bucket)),mem⟩ := by
  have live : liveAt ((env x).slots f) store = .ok x.table.storage := (env x).held a
  have pos : readArg ((env x).slots f) i = .ok x.pos.toUInt64 := (env x).arg j
  rw [Table.take live pos (x.valid.cursor_fit x.key) x.hit,Env.put,Env.put]; rfl

def reader [DecidableEq Instr] (p : Checked) (s : Bool) : Reader (env (s := s)) p where
  worker := worker? p s
  primitive op f m := match op with
    | .stake a i b =>
      if h : s = true ∧ f.object? a = some (.atom .before) ∧ f.number? i = some (.ref .pos) then
        let out := (f.set! a (.object (.atom .taken))).set! b (.object bucket)
        some ⟨true,out,m,fun x => by obtain ⟨rfl,store,pos⟩ := h; exact take x store pos⟩
      else none
    | op => structured? values op f m

end Remove

end Vive.Core.Reference.Library.WordMap
