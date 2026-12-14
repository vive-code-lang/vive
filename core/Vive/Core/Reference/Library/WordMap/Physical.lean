-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapInto.Dispose
import Vive.Core.Reference.Library.WordMap.Vacant
import Vive.Core.Reference.Library.Sparse.Encoding

/-! Relate the table used for lookup to the bucket row
    inspected by shared and consuming cursors and by clear. -/
namespace Vive.Core.Reference.Library.WordMap

def Pair.fields [KeyForm K] (read : Pair K → Value) (x : Pair K) : MapScan.Pair :=
  ⟨KeyForm.hash x.key,KeyForm.stored x.key,read x⟩

namespace Table
section
variable {K : Type} [KeyForm K] (t : Table K) (fit : t.width < UInt64.size) (read : Pair K → Value)

def row : MapScan.Table :=
  ⟨t.cells.map (Option.map (Pair.fields read)),mask t.width,by simpa [width] using fit⟩

theorem suffix (i : Nat) :
    (t.row fit read).items i = ((t.cells.toList.drop i).filterMap id).map (Pair.fields read) := by
  have entries (xs : List (Option (Pair K))) :
      (xs.map (Option.map (Pair.fields read))).filterMap id = (xs.filterMap id).map (Pair.fields read) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases x
      · exact ih
      · exact congrArg (List.cons _) ih
  simp [MapScan.Table.items,row,←List.map_drop,entries]

theorem row_len : (t.row fit read).len=t.len := by
  have h := congrArg List.length (t.suffix fit read 0)
  simpa [MapScan.Table.items,MapScan.Table.len,len,entries] using h

theorem row_cells : (t.row fit read).cells=t.buckets read := by
  simp only [MapScan.Table.cells,row,buckets,Array.map_map]
  congr 1
  funext x;cases x <;> rfl

theorem sameRow : (t.row fit read).row=t.storage read := by
  rw [MapScan.Table.row,row_len,row_cells];rfl

theorem sameOwner : (t.row fit read).owner=t.owner read := by
  rw [MapScan.Table.owner,sameRow];rfl

end
variable (t : Table) (fit : t.width < UInt64.size) (read : Pair → Value)
theorem disposeWords (x : MapInto.Cursor) (h : x.t=t.row fit wordValue) : x.disposed=x.mem := by
  have inert (xs : List Pair) (mem : Memory) :
      (xs.map (Pair.fields wordValue)).foldl MapInto.Cursor.dispose mem=mem := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have key : KeyForm.stored x.key=.word x.key := rfl
      simp only [List.map_cons,List.foldl_cons,MapInto.Cursor.dispose,Pair.fields,key,wordValue,release,ih]
  unfold MapInto.Cursor.disposed MapScan.Request.items
  rw [h,suffix,inert]

theorem recover (n : Nat) (layout : Layout n) :
    (blank n).Valid ∧ (blank n).owner read=MapInto.blank n := by
  refine ⟨blank_valid layout,?_⟩
  rw [owner,blank_storage n read,blank_width];rfl

def sparse := Sparse.encode t.cells.toList (·.record read) 0

theorem clearRow : Sparse.entry 0 (t.sparse read)=t.storage read := by
  have count : Sparse.count (t.sparse read)=t.len := Sparse.quantity ..
  rw [Sparse.entry,count]
  simp [Sparse.cells,Sparse.pad,sparse,Sparse.encode,storage,buckets,←List.map_toArray]

theorem clearWords (m : Memory) : Sparse.dispose (t.sparse wordValue) m=m :=
  Sparse.inert _ _ _ _ Pair.trivial

end Table
end Vive.Core.Reference.Library.WordMap
