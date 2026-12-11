-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Issuance

/-! The compiler assigns a shared region to each payload in procedure
    order and then local-slot order. The pool includes raw bytes, so
    equal decoded operands share an index regardless of their spelling. -/
namespace ViveProofs.Compiler.ByteLiterals
open Vive.Core

export Vive.Core.ByteLiterals (Payload Pool)
export Vive.Core.ByteLiterals.Order (register collect values literals contents reindex relocate finalPool
  collect_unique indexed intern_eq reindex_literal)

@[simp] theorem values_reindex : values (reindex pool s) = values s := by
  simp [values, Function.comp_def]

@[simp] theorem reindex_twice : reindex another (reindex pool s) = reindex another s := by
  rw [reindex, reindex_literal]
  cases hit : s.byteLiteral <;> simp [reindex, hit]

@[simp] theorem literals_relocate : literals (relocate pool q) = literals q := by
  simp [literals, relocate, List.flatMap_map]

@[simp] theorem relocate_twice : relocate another (relocate pool q) = relocate another q := by
  simp [relocate, List.map_map, Function.comp_def]

@[simp] theorem intern_contents : contents (ByteLiterals.intern p) = contents p := by
  rw [intern_eq]
  simp [contents, List.flatMap_map]

@[simp] theorem intern_pool : (ByteLiterals.intern p).byteData = finalPool p := by rw [intern_eq]

@[simp] theorem intern_final : finalPool (ByteLiterals.intern p) = finalPool p := by
  rw [finalPool, intern_contents, intern_pool]
  by_cases h : contents p = [] <;> simp [h, finalPool]

/-- A repeat pass after linking or specialization has no effect once
    the program uses canonical region indices. -/
theorem idempotent (p : Checked) : ByteLiterals.intern (ByteLiterals.intern p) = ByteLiterals.intern p := by
  rw [intern_eq (ByteLiterals.intern p), intern_final, intern_eq]
  simp [List.map_map, Function.comp_def]

theorem pool_spec (h : contents p ≠ []) :
    (ByteLiterals.intern p).byteData.toList.Nodup ∧
      ∀ x, x ∈ (ByteLiterals.intern p).byteData ↔ x ∈ contents p := by
  rw [intern_pool, finalPool, if_neg h]
  exact ⟨collect_unique (by simp), fun _ => by simp⟩

/-- Membership concerns the slots that initialize the procedure frame. -/
def Contains (p : Checked) (b : ByteLiteral) :=
  ∃ q ∈ p.procs, ∃ s ∈ q.decl.locals, s.byteLiteral = some b

def Linked (p : Checked) := ∀ b, Contains p b → b.data ∈ p.byteData ∧ b.region = p.byteData.idxOf b.data

theorem Contains.content (h : Contains p b) : b.data ∈ contents p := by
  obtain ⟨q,m,s,n,v⟩ := h
  exact List.mem_flatMap.mpr ⟨q,m,List.mem_flatMap.mpr ⟨s,n,by simp [values, v]⟩⟩

theorem linked (p : Checked) : Linked (ByteLiterals.intern p) := by
  rintro b ⟨q,member,s,slot,lit⟩
  exact ByteLiterals.intern_position member slot lit

theorem Linked.lookup (h : Linked p) (m : Contains p b) : p.byteData[b.region]? = some b.data := by
  rw [(h b m).2]
  exact indexed (h b m).1

/-- Two literal descriptors share a region exactly when they contain
    equal bytes, even in distinct procedures. -/
theorem Linked.shared_iff (h : Linked p) (left : Contains p a) (right : Contains p b) :
    a.region = b.region ↔ a.data = b.data := by
  constructor
  · intro eq
    have found := h.lookup left
    rw [eq, h.lookup right] at found
    exact Option.some.inj found.symm
  · intro eq
    rw [(h _ left).2, (h _ right).2, eq]

end ViveProofs.Compiler.ByteLiterals
