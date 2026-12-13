-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Iteration.Operations
import Vive.Core.Reference.Library.Adapter.Structure

/-! Symbolic physical layouts for the iterator and the additional drain
    wrapper. Separate the empty and nonempty cases by the head pair. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Iteration

namespace Inspect
open Adapter

structure Sample (live : Bool) where
  cur : Cursor
  valid : cur.Ready
  item : Pair
  head : cur.head = if live then some item else none
  policy : RunPolicy
  mem : Memory

def Sample.of (c : Cursor) (ok : c.Ready) (policy : RunPolicy) (m : Memory) : Sample c.head.isSome :=
  ⟨c,ok,c.head.getD ⟨0,0⟩,by cases c.head <;> rfl,policy,m⟩

theorem Sample.empty (x : Sample s) : x.cur.len = 0 ↔ s = false := by
  rw [←x.cur.empty,x.head]
  cases s <;> simp
theorem Sample.has (x : Sample s) : x.cur.head.isSome = s := by rw [x.head]; cases s <;> rfl

inductive Mark where | pos | newPos | len | width | mask | key | value
  deriving DecidableEq

abbrev Slot := Symbol Mark (Payload Mark Bool)
abbrev Part := Payload Mark Bool
abbrev Frame := Structured Mark Bool

def values (t : Task) (x : Sample s) : Env Mark Bool where
  scalar
    | .pos => x.cur.pos.toUInt64
    | .newPos => x.cur.rest.pos.toUInt64
    | .len => x.cur.len.toUInt64
    | .width => x.cur.width.toUInt64
    | .mask => mask x.cur.width
    | .key => x.item.key
    | .value => x.item.value
  object changed := if changed then x.cur.rest.table.storage else x.cur.table.storage
  memory index := if index = 0 then x.mem else x.cur.table.disposed x.mem
  policy := x.policy
  units := t.units x.cur

abbrev env (t : Task) (x : Sample s) := (values t x).structured

def reg (v : Mark) : Slot := .word (.ref v)
def zero : Slot := .word (.lit 0)
def map : Part := .tuple [.atom false,.word (.ref .mask)]

def owner (k : Kind) (changed : Bool) (pos : Number Mark) : Part :=
  let v := Payload.tuple [.atom changed,.word pos]
  if k = .into then v else .tuple [v]
def cursor (k : Kind) := owner k false (.ref .pos)
def held (k : Kind) := (cursor k).symbol
def counter (k : Kind) := (Payload.ref (cursor k)).symbol
def boxed (success : Bool) (v : Part) := (Payload.tuple [.word (.lit (if success then 0 else 1)),v]).symbol

def input : Task → Frame
  | .public_ (.enter _) => #[map.symbol,.vacant]
  | .public_ (.count k) => #[counter k,.vacant,.vacant]
  | .public_ .recover => #[held .drain,.vacant]
  | .public_ (.release k) | .next k => #[held k,.vacant,.vacant]
  | .finish .into => #[held .into]
  | .finish .drain => #[held .drain,.vacant]
  | .releaseMap => #[map.symbol]

def out (s : Bool) : Task → Frame
  | .public_ (.enter k) => #[.vacant,boxed true (owner k false (.lit 0))]
  | .public_ (.count k) => #[counter k,zero,reg .len]
  | .public_ .recover => #[.vacant,if s then boxed false (cursor .drain) else boxed true map]
  | .public_ (.release _) => #[.vacant,zero,zero]
  | .next k => #[(owner k true (.ref .newPos)).symbol,if s then reg .key else .vacant,if s then reg .value else .vacant]
  | .finish .into => if s then #[held .into] else #[.vacant]
  | .finish .drain => if s then #[held .drain,.vacant] else #[.vacant,map.symbol]
  | .releaseMap => if s then #[map.symbol] else #[.vacant]

def final (s : Bool) : Task → Nat
  | .public_ (.release _) => 1
  | .finish .into | .releaseMap => if s then 0 else 1
  | _ => 0

theorem inputs (x : Sample s) (t work : Task) : (env work x).slots (input t) = t.args x.cur := by
  cases t with
  | public_ q => cases q <;> first | rfl | (rename_i k; cases k <;> rfl)
  | next k | finish k => cases k <;> rfl
  | releaseMap => rfl

theorem outputs (x : Sample s) (t work : Task) : (env work x).slots (out s t) = t.output x.cur := by
  have e := x.empty
  cases t with
  | public_ q =>
    cases q with
    | release k => rfl
    | count k | enter k => cases k <;> rfl
    | recover =>
      unfold Task.output Operation.output recovery
      simp only [e]
      cases s <;> rfl
  | next k =>
    unfold Task.output Iteration.output
    rw [x.head]
    cases k <;> cases s <;> rfl
  | finish k =>
    unfold Task.output
    cases k <;> simp only [e] <;> cases s <;> rfl
  | releaseMap => simp only [Task.output,e]; cases s <;> rfl

theorem memory (x : Sample s) (t : Task) : (env t x).memory (final s t) = t.final x.cur x.mem := by
  have e := x.empty
  cases t with
  | public_ q => cases q <;> rfl
  | next k => rfl
  | releaseMap => simp only [Task.final,e]; cases s <;> rfl
  | finish k =>
    cases k with
    | drain => rfl
    | into =>
      simp only [Task.final,e]
      cases s <;> rfl

end Inspect

end Iteration

end Vive.Core.Reference.Library.WordMap
