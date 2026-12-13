-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapInto.Step
import Vive.Core.Reference.Library.WordMap.Iteration.Model
import Vive.Core.Reference.Library.WordMap.Storage

/-! A ready word map specializes the physical transfer to its indexed
    bucket sequence and its own first remaining pair. -/
namespace Vive.Core.Reference.Library.WordMap.Iteration.Next
open Machine

abbrev Kernel := MapInto.Kernel
abbrev kernel? [DecidableEq Instr] := MapInto.kernel?

theorem Kernel.yields (c : Kernel q) (v : Cursor.Ready cur) :
    Returns p policy MapInto.budget (frame q (args .into cur)) m cur.head.isSome (output .into cur) m := by
  have width : cur.table.buckets.size < UInt64.size := by
    rw [Table.buckets_size];exact v.layout.fits
  have count : cur.table.len < UInt64.size := Nat.lt_of_le_of_lt cur.table.len_le v.layout.fits
  have pos : cur.pos < UInt64.size := Nat.lt_of_le_of_lt v.bound v.layout.fits
  cases e : cur.head with
  | none =>
    have empty : cur.table.len = 0 := cur.empty.mp e
    rw [output,Cursor.rest_none e,e]
    change Returns p policy MapInto.budget (frame q (MapInto.input cur.table.storage cur.pos.toUInt64)) m false
      (MapInto.input cur.table.storage cur.pos.toUInt64) m
    rw [Table.storage,empty]
    exact (MapInto.Kernel.empty c).extend (by decide)
  | some x =>
    have nonempty : cur.table.len ≠ 0 := by intro h;rw [cur.empty.mpr h] at e;contradiction
    have hit := (v.hit e).1
    have bucket : cur.table.buckets[cur.found]?.join = some x.record := by rw [Table.buckets_at,hit];rfl
    have find : IndexedBuffer.findOccupied cur.table.buckets cur.pos.toUInt64.toNat cur.table.buckets.size = cur.found := by
      rw [UInt64.toNat_ofNat_of_lt' pos,Table.buckets_size];rfl
    rw [output,Cursor.rest,e]
    change Returns p policy MapInto.budget (frame q (MapInto.input cur.table.storage cur.pos.toUInt64)) m true
      #[some (MapInto.cursor (cur.table.put cur.found none).storage (cur.found+1).toUInt64),word x.key,word x.value] m
    rw [Table.erase_storage hit]
    exact MapInto.Kernel.yields c nonempty count width find bucket
end Vive.Core.Reference.Library.WordMap.Iteration.Next
