-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Memory

/-! The backing word’s concrete storage transitions. The parsed initialization asks for exactly eight bytes. A successful put and take carry the same allocation identity across the change in length, and the parsed release returns a receipt for that allocation and clears all three descriptor fields. -/
namespace Vive.C.Sync.Lock

variable {h : Heap} {e : Choices} {ptr val : UInt64} (lib : Library header text)

private theorem init (lib : Library header text) (e : Choices) :
    Resources.Growth.init header e.alloc 1 8 =
    some ⟨e.data.map (fun id => Resources.Storage.mk (some id.toNat) 1 0 .buffer),some ⟨none,8,e.data.map UInt64.toNat⟩⟩ := by
  rw [Resources.Growth.initializes lib.growth (by decide)]
  change some (Resources.Growth.call _ _ 8 1) = _
  cases e with | mk pick v => cases pick <;> rfl

theorem exhausted (lib : Library header text) (no : e.data = none) :
    run header text h e .init = some ⟨.refused,h,[.reserve ⟨none,8,none⟩]⟩ := by
  simp [run,create,init lib,no]

theorem allocated (lib : Library header text) (pick : e.data = some ptr) (free : h.cells ptr = none) (nonzero : ptr ≠ 0) :
    run header text h e .init = some ⟨.buffer (empty ptr),h.write ptr (some none),[.reserve ⟨none,8,some ptr.toNat⟩]⟩ := by
  simp [run,create,init lib,pick,Buffer.ofStorage,empty,free,nonzero,guard]

theorem written (hold : h.cells ptr = some prev) :
    run header text h e (.put (empty ptr) val) = some ⟨.buffer (full ptr),h.write ptr (some (some val)),[.write ptr val]⟩ := by
  simp [run,push,empty,hold,full,guard]

theorem popped (hold : h.cells ptr = some (some val)) :
    run header text h e (.take (full ptr)) = some ⟨.item (empty ptr) val,h,[.read ptr val]⟩ := by
  simp [run,take,empty,full,hold,guard]

theorem deallocated (lib : Library header text) (nonzero : ptr ≠ 0) (hold : h.cells ptr = some prev) :
    run header text h e (.free (empty ptr)) = some ⟨.buffer vacant,h.write ptr none,[.free ⟨some ptr.toNat,1⟩]⟩ := by
  simp [run,release,lib.retire.parsed,Resources.Header.links,Resources.retire,Resources.Storage.cleared,
    Resources.Storage.allocation,Buffer.storage,Buffer.ofStorage,nonzero,hold,guard,empty,vacant]

namespace Heap
@[simp] theorem written (h : Heap) : (h.write p x).cells p = x := by simp [write]
@[simp] theorem put (h : Heap) : (h.exchange k v).shared k = v := by simp [exchange,Shared.put]
@[simp] theorem word (h : Heap) : (h.exchange k v).cells = h.cells := rfl
@[simp] theorem mutex (h : Heap) : (h.write k v).shared = h.shared := rfl
@[simp] theorem overwrite (h : Heap) : (h.write k a).write k b = h.write k b := by
  unfold write; congr 1; funext i; by_cases eq : k = i <;> simp [eq]
@[simp] theorem restore {h : Heap} (free : h.cells k = none) : h.write k none = h := by
  cases h; unfold write; congr 1; funext i; by_cases eq : k = i <;> simp_all
@[simp] theorem replace (h : Heap) : (h.exchange k a).exchange k b = h.exchange k b := by
  unfold exchange; congr 1; funext i; by_cases eq : i = k <;> simp [Shared.put,eq]
@[simp] theorem recover {h : Heap} (free : h.shared k = none) : h.exchange k none = h := by
  cases h; unfold exchange; congr 1; funext i; by_cases eq : i = k <;> simp_all [Shared.put]
theorem commute (h : Heap) : (h.exchange k x).write ptr y = (h.write ptr y).exchange k x := rfl
end Heap

end Vive.C.Sync.Lock
