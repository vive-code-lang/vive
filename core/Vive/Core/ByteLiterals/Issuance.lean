-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Order

/-! Each literal descriptor in a checked worker identifies the exact
    byte array stored at its index, including when interning reused an
    earlier identical literal from another worker. -/
namespace Vive.Core.ByteLiterals

def Located (data : Pool) (s : Slot) :=
  ∀ lit, s.byteLiteral = some lit → data[lit.region]? = some lit.data

def Declared (data : Pool) (q : CheckedProc) := ∀ s ∈ q.decl.locals, Located data s

def Interned (p : Checked) := ∀ q ∈ p.procs, Declared p.byteData q

open Order

/-- The slot names the first occurrence of its payload in the final pool. -/
theorem intern_position (member : q ∈ (intern p).procs) (slot : s ∈ q.decl.locals)
    (lit : s.byteLiteral = some b) :
    b.data ∈ (intern p).byteData ∧ b.region = (intern p).byteData.idxOf b.data := by
  rw [intern_eq] at member ⊢
  obtain ⟨origin, found, rfl⟩ := List.mem_map.mp member
  obtain ⟨src, here, rfl⟩ := List.mem_map.mp slot
  rw [reindex_literal] at lit
  cases h : src.byteLiteral <;> simp [h] at lit
  cases lit
  rename_i v
  have stored : v.data ∈ contents p :=
    List.mem_flatMap.mpr ⟨origin, found, List.mem_flatMap.mpr ⟨src, here, by simp [values, h]⟩⟩
  exact ⟨by simp [finalPool, List.ne_nil_of_mem stored, stored], rfl⟩

theorem intern_issued (p : Checked) : Interned (intern p) := by
  intro q member s slot b lit
  obtain ⟨stored, index⟩ := intern_position member slot lit
  rw [index]
  exact indexed stored

end Vive.Core.ByteLiterals
