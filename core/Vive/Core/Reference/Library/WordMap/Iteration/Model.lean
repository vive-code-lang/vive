-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Rehash.Model
import Vive.Core.Reference.Library.WordMap.Query

/-! An owning map iterator consists of the remaining sparse backing
    and the next scan position. Its logical contents are exactly the
    surviving pairs in physical order. A drain wraps the same iterator. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Iteration

inductive Kind where | into | drain
  deriving DecidableEq, Repr

structure Cursor where
  table : Table
  pos : Nat

namespace Cursor
variable {c : Cursor} {t : Table}

def fromMap (t : Table) := Cursor.mk t 0
def width (c : Cursor) := c.table.width
def len (c : Cursor) := c.table.len
def entries (c : Cursor) := c.table.entries

structure Ready (c : Cursor) : Prop where
  layout : Layout c.width
  bound : c.pos ≤ c.width
  sparse : c.table.EmptyBefore c.pos

theorem Ready.fresh (layout : Layout t.width) : Ready (fromMap t) :=
  ⟨layout,Nat.zero_le _,fun _ h => (Nat.not_lt_zero _ h).elim⟩

def value (c : Cursor) (k : Kind) :=
  let v := Value.record [c.table.storage,.word c.pos.toUInt64]
  if k = .into then v else .record [v]

def head (c : Cursor) := c.entries.head?
def found (c : Cursor) := c.table.first c.pos
def skip (c : Cursor) := if c.head.isSome then c.found-c.pos else 0
def rest (c : Cursor) := if c.head.isSome then Cursor.mk (c.table.put c.found none) (c.found+1) else c

theorem empty (c : Cursor) : c.head = none ↔ c.len = 0 := by
  unfold head len Table.len entries
  cases c.table.entries <;> simp

@[simp] theorem rest_width (c : Cursor) : c.rest.width = c.width := by
  unfold rest; split <;> simp [width]

theorem rest_none (none_ : c.head = none) : c.rest = c := by simp [rest,none_]
theorem skip_none (none_ : c.head = none) : c.skip = 0 := by simp [skip,none_]

theorem Ready.hit (v : c.Ready) (h : c.head = some x) :
    c.table.at? c.found = some x ∧ c.pos ≤ c.found ∧ c.table.EmptyBefore c.found := by
  have count : 0 < c.len := by
    by_cases z : c.len = 0
    · rw [(c.empty.mpr z)] at h; contradiction
    · omega
  obtain ⟨p,hit,le,first⟩ := Table.found v.sparse count
  have all := Table.entries_head first hit
  have eq : p = x := by simpa [head,entries,all] using h
  exact ⟨eq ▸ hit,le,first⟩

theorem Ready.next (v : c.Ready) : c.rest.Ready := by
  cases h : c.head with
  | none => rwa [rest_none h]
  | some x =>
    obtain ⟨e,_,p⟩ := v.hit h
    have inside := Table.inside e
    rw [rest,if_pos (by simp [h])]
    exact ⟨by simpa [width] using v.layout,by simpa [width],Table.advance p inside⟩

theorem Ready.order (v : c.Ready) (head_ : c.head = some x) : c.entries = x :: c.rest.entries := by
  obtain ⟨hit,_,p⟩ := v.hit head_
  simpa [entries,rest,head_] using Table.entries_head p hit

theorem Ready.count (v : c.Ready) (head_ : c.head = some x) : c.rest.len+1 = c.len :=
  (congrArg List.length (v.order head_)).symm

theorem Ready.circuit (v : c.Ready) (head_ : c.head = some x) :
    c.width-c.pos = c.skip+1 + (c.rest.width-c.rest.pos) := by
  obtain ⟨hit,le,_⟩ := v.hit head_
  have lt : c.found < c.width := Table.inside hit
  rw [rest_width]
  simp only [skip,rest,head_,Option.isSome_some,↓reduceIte]
  omega

end Cursor

def args (k : Kind) (c : Cursor) := #[some (c.value k),none,none]
def output (k : Kind) (c : Cursor) :=
  #[some (c.rest.value k),c.head.map (fun x => Value.word x.key),c.head.map (fun x => Value.word x.value)]

end Iteration

end Vive.Core.Reference.Library.WordMap
