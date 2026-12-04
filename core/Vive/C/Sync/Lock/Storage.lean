-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Memory

/-! The backing word’s concrete storage transitions. The parsed initialization asks for exactly eight bytes. A successful put and take carry the same allocation identity across the change in length, and the parsed release returns a receipt for that allocation and clears all three descriptor fields. -/
namespace Vive.C.Sync.Lock

variable {h : Heap} {e : Choices} {ptr val : UInt64} (lib : Library header text)

namespace Sized
variable {h : Heap α} {val : α} {bytes : UInt64}

private theorem init (lib : Library header text) (e : Choices) (size : 0 < bytes.toNat) :
    Resources.Growth.init header e.alloc 1 bytes =
    some ⟨e.data.map (fun id => Resources.Storage.mk (some id.toNat) 1 0 .buffer),some ⟨none,bytes,e.data.map UInt64.toNat⟩⟩ := by
  rw [Resources.Growth.initializes lib.growth size]
  have fits : bytes.toNat < 2^64 := UInt64.toNat_lt bytes
  simp [Resources.Growth.plan,Resources.Growth.vacant,fits]
  cases e with | mk pick v => cases pick <;> rfl

theorem exhausted (lib : Library header text) (size : 0 < bytes.toNat) (no : e.data = none) :
    run header text h e .init bytes = some ⟨.refused,h,[.reserve ⟨none,bytes,none⟩]⟩ := by
  simp [run,create,init lib _ size,no]

theorem allocated (lib : Library header text) (size : 0 < bytes.toNat) (pick : e.data = some ptr) (free : h.cells ptr = none) (nonzero : ptr ≠ 0) :
    run header text h e .init bytes = some ⟨.buffer (empty ptr),h.write ptr (some none),[.reserve ⟨none,bytes,some ptr.toNat⟩]⟩ := by
  simp [run,create,init lib _ size,pick,Buffer.ofStorage,empty,free,nonzero,guard]

theorem written (hold : h.cells ptr = some prev) :
    run header text h e (.put (empty ptr) val) bytes = some ⟨.buffer (full ptr),h.write ptr (some (some val)),[.write ptr val]⟩ := by
  simp [run,push,empty,hold,full,guard]

theorem popped (hold : h.cells ptr = some (some val)) :
    run header text h e (.take (full ptr)) bytes = some ⟨.item (empty ptr) val,h,[.read ptr val]⟩ := by
  simp [run,take,empty,full,hold,guard]

theorem deallocated (lib : Library header text) (nonzero : ptr ≠ 0) (hold : h.cells ptr = some prev) :
    run header text h e (.free (empty ptr)) bytes = some ⟨.buffer vacant,h.write ptr none,[.free ⟨some ptr.toNat,1⟩]⟩ := by
  simp [run,release,lib.retire.parsed,Resources.Header.links,Resources.retire,Resources.Storage.cleared,
    Resources.Storage.allocation,Buffer.storage,Buffer.ofStorage,nonzero,hold,guard,empty,vacant]

end Sized

theorem exhausted (lib : Library header text) (no : e.data = none) :
    run header text h e .init = some ⟨.refused,h,[.reserve ⟨none,8,none⟩]⟩ := Sized.exhausted lib (by decide) no

theorem allocated (lib : Library header text) (pick : e.data = some ptr) (free : h.cells ptr = none) (nonzero : ptr ≠ 0) :
    run header text h e .init = some ⟨.buffer (empty ptr),h.write ptr (some none),[.reserve ⟨none,8,some ptr.toNat⟩]⟩ := Sized.allocated lib (by decide) pick free nonzero

theorem written (hold : h.cells ptr = some prev) :
    run header text h e (.put (empty ptr) val) = some ⟨.buffer (full ptr),h.write ptr (some (some val)),[.write ptr val]⟩ := Sized.written hold

theorem popped (hold : h.cells ptr = some (some val)) :
    run header text h e (.take (full ptr)) = some ⟨.item (empty ptr) val,h,[.read ptr val]⟩ := Sized.popped hold

theorem deallocated (lib : Library header text) (nonzero : ptr ≠ 0) (hold : h.cells ptr = some prev) :
    run header text h e (.free (empty ptr)) = some ⟨.buffer vacant,h.write ptr none,[.free ⟨some ptr.toNat,1⟩]⟩ := Sized.deallocated lib nonzero hold

namespace Heap
@[simp] theorem written (h : Heap α) : (h.write p x).cells p = x := by simp [write]
@[simp] theorem put (h : Heap α) : (h.exchange k v).shared k = v := by simp [exchange,Shared.put]
@[simp] theorem word (h : Heap α) : (h.exchange k v).cells = h.cells := rfl
@[simp] theorem mutex (h : Heap α) : (h.write k v).shared = h.shared := rfl
@[simp] theorem overwrite (h : Heap α) : (h.write k a).write k b = h.write k b := by
  unfold write; congr 1; funext i; by_cases eq : k = i <;> simp [eq]
@[simp] theorem restore {h : Heap α} (free : h.cells k = none) : h.write k none = h := by
  cases h; unfold write; congr 1; funext i; by_cases eq : k = i <;> simp_all
@[simp] theorem replace (h : Heap α) : (h.exchange k a).exchange k b = h.exchange k b := by
  unfold exchange; congr 1; funext i; by_cases eq : i = k <;> simp [Shared.put,eq]
@[simp] theorem recover {h : Heap α} (free : h.shared k = none) : h.exchange k none = h := by
  cases h; unfold exchange; congr 1; funext i; by_cases eq : i = k <;> simp_all [Shared.put]
theorem commute (h : Heap α) : (h.exchange k x).write ptr y = (h.write ptr y).exchange k x := rfl
end Heap

end Vive.C.Sync.Lock
