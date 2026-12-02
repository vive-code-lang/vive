-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.LoopStorage
import Vive.Core.Optimize.Loops.Storage.CursorProof

namespace Vive.Core.Native.Emitter
open Reference Loops.Storage

private theorem filtered {o : Option α} (hit : o.filter accept = some value) :
    o = some value ∧ accept value := by
  cases o <;> simp [Option.filter] at hit
  exact ⟨congrArg some hit.2,hit.2 ▸ hit.1⟩

/-- The stored flag covers a read of the borrowed directory on every
    worker visit. This bound is independent of link validity. -/
theorem metadata_bound {e : Emitter} (chosen : e.storageSite? pc (.load d view i) = some site)
    (a : Cursor.Storage site.schema) (gate : a.gate) (root : a.has start site.root .root)
    (shape : e.proc.decl.slots.length ≤ start.size)
    (path : Analysis.Visit (RawStep e.proc policy) start pc s) :
    ∃ offset, readArg s i = .ok offset ∧ liveAt s view = .ok (.reference (.owner a.receipt a.words)) ∧
      offset.toNat < a.words.size ∧ ∃ value, runOp policy s memory (.load d view i) =
        .ok ⟨true,s.set! d (some (.word value)),memory⟩ := by
  obtain ⟨picked,match_⟩ := filtered chosen
  have checked := e.loops.storage.checked site (Array.mem_of_find?_eq_some picked)
  split at match_ <;> try contradiction
  rename_i code emitted
  cases emitted
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at match_
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := match_
  obtain ⟨offset,read,store,within⟩ := Cursor.read_at checked gate shape root path code
  have size : a.mask.toNat+1 + a.cells.size ≤ a.words.size := by unfold Cursor.Storage.gate at gate; omega
  exact ⟨offset,read,store,within.fits size,Directory.read_word within size read store⟩

/-- Collection probes keep the original sparse-cell check. Publication
    diagnostics and the directory flag cannot authorize a borrow. -/
theorem cell_checked (e : Emitter) : e.storageSite? pc (.borrowCell d view i) = none := by
  cases selected : e.loops.storage.guardAt? pc <;> simp [storageSite?,selected,Option.filter]

/-- A valid entry directory would also make the sparse borrow succeed.
    The gate alone does not establish this stronger invariant. -/
theorem linked_cell {e : Emitter} (chosen : site ∈ e.loops.storage.sites) (linked_ : site.linkedIndex)
    (code : e.proc.code[site.cell]? = some (.step (.borrowCell d view i) yes no))
    (a : Cursor.Storage site.schema) (gate : a.gate) (root : a.has start site.root .root)
    (shape : e.proc.decl.slots.length ≤ start.size)
    (links : Directory.Valid (Directory.project (a.mask.toNat+1) a.words a.cells))
    (path : Analysis.Visit (RawStep e.proc policy) start site.cell s) :
    ∃ k value, readArg s i = .ok k ∧ a.cells[k.toNat]?.join = some value ∧
      runOp policy s memory (.borrowCell d view i) = .ok ⟨true,s.set! d (some (.reference value)),memory⟩ := by
  have checked := e.loops.storage.checked site chosen
  rw [linked_] at checked
  obtain ⟨link,read,store,⟨src,accessible,got⟩,valid⟩ := Cursor.borrow_at checked gate shape root path code
  obtain ⟨value,present,done⟩ := Directory.borrow (policy := policy) (dst := d) (memory := memory)
    links accessible got valid read store
  have enough : (1 : UInt64) ≤ link := UInt64.le_iff_toNat_le.mpr (by simpa using valid)
  exact ⟨_,_,read,by simpa [UInt64.toNat_sub_of_le _ _ enough] using present,done⟩

end Vive.Core.Native.Emitter
