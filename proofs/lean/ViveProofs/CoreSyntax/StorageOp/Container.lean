-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve
import ViveProofs.Text.Prefix
import ViveProofs.Text.Split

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

theorem integer (h : Container k) : IntFn.parse? k = none := by
  unfold IntFn.parse?
  split <;> first | rfl | (exfalso; revert h; decide)

theorem lane (h : Container k) : IR.LaneOp.parse? k = none := by
  cases found : IR.LaneOp.parse? k with
  | none => rfl
  | some op =>
    rw [(IR.LaneOp.parse?_iff ..).mp found] at h
    exfalso; cases op <;> revert h <;> decide

theorem float (h : Container k) : k.startsWith "fp." = false := by
  apply Bool.eq_false_iff.mpr
  intro pre
  have start := Text.splitOn_head k '.'
  obtain ⟨_,eq⟩ := (Text.startsWith_iff ..).mp pre
  rw [eq] at start
  have e : (k.splitOn ".").head! = "fp" := start
  rcases h.root with a | a <;> rw [e] at a <;> contradiction

theorem library (h : Container k) : (Vive.Std.Library.resolve (k.splitOn ".").head!).isOk = false := by
  rcases h.root with a|a <;> rw [a] <;> rfl

theorem bank (h : Container k) : ["save","restore","copy","views","cleanup"].contains k = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have e := List.contains_iff_mem.mp hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl <;> revert h <;> decide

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
