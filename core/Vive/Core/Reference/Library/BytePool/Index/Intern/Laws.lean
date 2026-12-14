-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Index.Intern.Model

/-! Publication indexes the next row by its entire spelling.
    A refusal can change capacities while preserving every binding. -/
namespace Vive.Core.Reference.Library.BytePool.Index.Intern.Input
open WordMap
variable (x : Input)

theorem publication (h : x.published) : x.rows=x.append.inserted := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  simp [rows,Append.Input.result,a,b]

theorem unchanged (h : x.published=false) : x.rows.bytes=x.pool.bytes ∧ x.rows.entries=x.pool.entries := by
  unfold rows
  split
  · rename_i yes
    have no : x.append.ok=false := by simpa [published,yes] using h
    simp only [Append.Input.result,no,Bool.false_eq_true,↓reduceIte]
    exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem sized : x.table.len=x.rows.entries.size := by
  by_cases h : x.published
  · rw [x.publication h,table,if_pos h,Write.Request.written]
    obtain ⟨alloc,no,_⟩ := x.installed h
    rw [x.write.prepared.1.count (x.write.accepts alloc).nz,x.write.prepared.2.1,x.write.prepared.2.2]
    change x.t.len+(if x.found then 0 else 1)=(x.pool.entries.push x.append.row).size
    simp [no,x.count]
  · rw [table,if_neg h,(x.unchanged (Bool.eq_false_iff.mpr h)).2]
    exact x.write.prepared.2.1.trans x.count

theorem retains {i : Nat} {e : Entry} (h : x.pool.entries[i]?=some e) (valid : e.within x.pool) :
    x.rows.entries[i]?=some e ∧ e.within x.rows ∧ e.bytes x.rows=e.bytes x.pool := by
  by_cases yes : x.published
  · rw [x.publication yes]
    refine ⟨?_,x.append.preserves valid⟩
    have lt := (Array.getElem?_eq_some_iff.mp h).1
    change (x.pool.entries.push x.append.row)[i]?=_
    rw [Array.getElem?_push,if_neg (Nat.ne_of_lt lt),h]
  · obtain ⟨a,b⟩ := x.unchanged (Bool.eq_false_iff.mpr yes)
    unfold Entry.within Entry.bytes
    rw [a,b];exact ⟨h,valid,rfl⟩

theorem fresh (h : x.published) :
    x.rows.entries[x.id_.toNat]?=some x.append.row ∧
    x.append.row.within x.rows ∧ x.append.row.bytes x.rows=x.toRequest.key.val := by
  rw [x.publication h,x.ord]
  refine ⟨?_,x.append.spelling⟩
  change (x.pool.entries.push x.append.row)[x.pool.entries.size]?=_
  simp

theorem resident (i : Nat) (y : Pair) (at_ : x.table.at? i=some y) :
    ∃ e, x.rows.entries[y.value.toNat]?=some e ∧ e.within x.rows ∧ e.bytes x.rows=y.key.val := by
  obtain ⟨k,v⟩ := y
  have hit := Table.stored x.validTable.unique at_
  rw [x.binding] at hit
  split at hit
  · rename_i yes
    obtain ⟨ok,rfl⟩ := yes
    cases hit
    exact ⟨_,x.fresh ok⟩
  · obtain ⟨j,slot⟩ := Table.present hit
    obtain ⟨e,data,valid,text⟩ := x.toRequest.stored j _ slot
    obtain ⟨next,inside,eq⟩ := x.retains data valid
    exact ⟨e,next,inside,eq.trans text⟩

end Vive.Core.Reference.Library.BytePool.Index.Intern.Input
