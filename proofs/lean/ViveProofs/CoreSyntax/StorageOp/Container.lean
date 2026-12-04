-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Direct

/-! Buffer and sparse-slot commands have their own opcode
    namespaces. Their first component distinguishes them from
    integer, lane, floating, protocol and word instructions. -/
namespace ViveProofs.CoreSyntax.StorageOp
open Vive.Core
open Vive.Core.Check (wordBin wordCmp)

def Prefix (pre name : String) := name.toList.take pre.toList.length = pre.toList

instance : Decidable (Prefix p k) := by unfold Prefix; infer_instance

theorem Prefix.parts (h : Prefix p k) : ∃ tail, k.toList = p.toList ++ tail :=
  ⟨_,by have e := (List.take_append_drop p.toList.length k.toList).symm; rw [h] at e; exact e⟩

theorem Prefix.starts (h : Prefix p k) : k.startsWith p := (Text.startsWith_iff ..).mpr h.parts

def Container (k : String) := Prefix "buffer." k ∨ Prefix "slots." k

instance : Decidable (Container k) := by unfold Container; infer_instance

namespace Container

theorem avoids (h : Container k) (bad : ¬ Container name) : k ≠ name := fun eq => bad (eq ▸ h)

theorem root (h : Container k) : (k.splitOn ".").head! = "buffer" ∨ (k.splitOn ".").head! = "slots" := by
  have start := Text.splitOn_head k '.'
  rcases h with b | s
  · obtain ⟨_,eq⟩ := b.parts
    rw [eq] at start; exact .inl start
  · obtain ⟨_,eq⟩ := s.parts
    rw [eq] at start; exact .inr start

theorem library (h : Container k) : (Vive.Std.Library.resolve (k.splitOn ".").head!).isOk = false := by
  rcases h.root with a|a <;> rw [a] <;> rfl

theorem bank (h : Container k) : ["save","restore","copy","views","cleanup"].contains k = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have e := List.contains_iff_mem.mp hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl <;> revert h <;> decide

theorem direct (c : Container key) : Direct key := by
  have h := c.root
  rw [root_iff] at h
  unfold Direct
  rcases h with e | e <;> rw [e] <;>
    exact ⟨by decide,by decide,by decide,rfl,fun hit => Bool.eq_false_iff.mp c.bank (List.contains_iff_mem.mpr hit)⟩

theorem integer (h : Container k) : IntFn.parse? k = none := h.direct.integer

theorem lane (h : Container k) : IR.LaneOp.parse? k = none := h.direct.lane

theorem float (h : Container k) : k.startsWith "fp." = false := h.direct.float

theorem binary (h : Container k) : wordBin k = none := by
  unfold wordBin; split
  · exfalso; revert h; decide
  · unfold IR.Bin.common?
    split <;> first | rfl | (exfalso; revert h; decide)

theorem cmp (h : Container k) : wordCmp k = none := by
  unfold wordCmp IR.Cmp.parse?
  split <;> first | rfl | (exfalso; revert h; decide)

theorem selection (h : Container k) (c : String) : k.splitOn "." ≠ ["select",c] := by
  intro eq
  rcases h.root with a | a <;> simp [eq,List.head!] at a

end Container
end ViveProofs.CoreSyntax.StorageOp
