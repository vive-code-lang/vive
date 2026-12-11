-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Memory.Spans

/-! Mapping symbolic cells and their byte offsets into a finite address space. -/
namespace Vive.Memory

/-- Placement for one address space of uniformly sized cells. The allocator supplies
the base of each live allocation. `addressSpace` is the exclusive byte upper bound. -/
structure Placement where
  sizes : Layout
  base : Nat → Nat
  cellBytes : Nat
  addressSpace : Nat

namespace Placement

def block (p : Placement) (i : Fin p.sizes.size) : Span :=
  ⟨0, p.base i, p.sizes[i.val] * p.cellBytes⟩

def valid (p : Placement) : Prop :=
  0 < p.cellBytes ∧
  (∀ i, (p.block i).start + (p.block i).len ≤ p.addressSpace) ∧
  ∀ i j, i ≠ j → (p.block i).disjoint (p.block j)

instance (p : Placement) : Decidable p.valid := by unfold valid; infer_instance

def byte (p : Placement) (a : Address) (k : Nat) : Nat :=
  p.base a.1 + (a.2 * p.cellBytes + k)

private theorem byte_lt_next {i j width k : Nat} (hij : i < j) (hk : k < width) :
    i * width + k < j * width :=
  calc
    i * width + k < i * width + width := Nat.add_lt_add_left hk _
    _ = (i + 1) * width := by simp [Nat.add_mul]
    _ ≤ j * width := Nat.mul_le_mul_right width hij

private theorem block_offset {p : Placement} {s : Span} {i k : Nat} (hf : s.fits p.sizes)
    (hi : i < s.len) (hk : k < p.cellBytes) :
    ∃ h : s.alloc < p.sizes.size,
      (s.start + i) * p.cellBytes + k < (p.block ⟨s.alloc, h⟩).len := by
  by_cases h : s.alloc < p.sizes.size
  · have size : s.start + s.len ≤ p.sizes[s.alloc] := by simpa [Span.fits, h] using hf
    refine ⟨h, ?_⟩
    change (s.start + i) * p.cellBytes + k < p.sizes[s.alloc] * p.cellBytes
    exact byte_lt_next (by omega) hk
  · simp [Span.fits, getElem?_neg p.sizes s.alloc h] at hf

theorem byte_inBounds {p : Placement} (hp : p.valid) {s : Span} {i k : Nat}
    (hf : s.fits p.sizes) (hi : i < s.len) (hk : k < p.cellBytes) :
    p.byte (s.addr i) k < p.addressSpace := by
  obtain ⟨h, hoff⟩ := block_offset hf hi hk
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hoff _) (hp.2.1 ⟨s.alloc, h⟩)

/-- Distinct symbolic cells stay separate at every intra-cell byte. Allocations
may be adjacent and empty spans may have an end at `addressSpace`. -/
theorem disjoint_bytes {p : Placement} (hp : p.valid) {s t : Span} (sep : s.disjoint t)
    (fs : s.fits p.sizes) (ft : t.fits p.sizes) {i j u v : Nat}
    (hi : i < s.len) (hj : j < t.len) (hu : u < p.cellBytes) (hv : v < p.cellBytes) :
    p.byte (s.addr i) u ≠ p.byte (t.addr j) v := by
  by_cases same : s.alloc = t.alloc
  · have ne := Span.disjoint_addr_ne sep hi hj
    have cells : s.start + i ≠ t.start + j := fun eq => ne (Prod.ext same eq)
    rcases Nat.lt_or_gt_of_ne cells with before | after
    · have bound := byte_lt_next before hu
      simp only [byte, Span.addr, same]
      omega
    · have bound := byte_lt_next after hv
      simp only [byte, Span.addr, same]
      omega
  · obtain ⟨hs, os⟩ := block_offset fs hi hu
    obtain ⟨ht, ot⟩ := block_offset ft hj hv
    have blocks := hp.2.2 ⟨s.alloc, hs⟩ ⟨t.alloc, ht⟩ (fun h => same (congrArg Fin.val h))
    exact fun eq => Span.disjoint_addr_ne blocks os ot (Prod.ext rfl eq)

/-- The result survives truncation to an ABI pointer word when the allocator's
address space fits. Taking `cellBytes = 4` quantifies over all four byte lanes. -/
theorem word_bytes_ne {p : Placement} (hp : p.valid) {bits : Nat} (space : p.addressSpace ≤ 2^bits)
    {s t : Span} (sep : s.disjoint t) (fs : s.fits p.sizes) (ft : t.fits p.sizes)
    {i j u v : Nat} (hi : i < s.len) (hj : j < t.len) (hu : u < p.cellBytes) (hv : v < p.cellBytes) :
    BitVec.ofNat bits (p.byte (s.addr i) u) ≠ BitVec.ofNat bits (p.byte (t.addr j) v) := by
  have bs := Nat.lt_of_lt_of_le (byte_inBounds hp fs hi hu) space
  have bt := Nat.lt_of_lt_of_le (byte_inBounds hp ft hj hv) space
  intro eq
  apply disjoint_bytes hp sep fs ft hi hj hu hv
  simpa [Nat.mod_eq_of_lt bs, Nat.mod_eq_of_lt bt] using congrArg BitVec.toNat eq

end Placement

/-- The guarded offset used by the native word-buffer example fits the owner
    and computes the mathematical address without machine-word wraparound. -/
theorem word_offset {start count index cap : UInt64} (base : start ≤ cap)
    (extent : count ≤ cap - start) (inside : index < count) :
    (start + index).toNat = start.toNat + index.toNat ∧ start + index < cap := by
  have bound := UInt64.le_iff_toNat_le.mp base
  have room := UInt64.le_iff_toNat_le.mp extent
  rw [UInt64.toNat_sub_of_le _ _ base] at room
  have off := UInt64.lt_iff_toNat_lt.mp inside
  have absolute : start.toNat + index.toNat < cap.toNat := by omega
  have width : cap.toNat < 2 ^ 64 := cap.toNat_lt_size
  have exactSum : (start + index).toNat = start.toNat + index.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans absolute width)]
  exact ⟨exactSum, UInt64.lt_iff_toNat_lt.mpr (exactSum ▸ absolute)⟩

end Vive.Memory
