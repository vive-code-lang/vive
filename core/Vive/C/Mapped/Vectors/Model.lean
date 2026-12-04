-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Growth.Results
import Vive.C.Resources.Header

/-! A dense word vector records its current allocation, live length, and
initialized cells. An access outside the live prefix is undefined. -/
namespace Vive.C.Mapped.Vectors

open Resources

structure Dense where
  storage : Storage
  values : Array UInt64
  deriving Repr, DecidableEq, Inhabited

def Dense.Valid (b : Dense) :=
  b.storage.phase = .buffer ∧ b.storage.len = b.values.size ∧ b.storage.readable b.values.size

theorem Dense.Valid.bound {b : Dense} (h : b.Valid) : b.storage.capacity < 2^64 := by
  obtain ⟨_,_,h⟩ := h
  simp only [Storage.readable,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.2

theorem Dense.Valid.capacity {b : Dense} (h : b.Valid) : b.storage.len ≤ b.storage.capacity := by
  obtain ⟨_,_,h⟩ := h
  simp only [Storage.readable,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1

theorem Dense.Valid.length {b : Dense} (h : b.Valid) : b.storage.len.toUInt64.toNat = b.values.size :=
  (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.capacity h.bound)).trans h.2.1

def Dense.push (b : Dense) (value : UInt64) : Dense :=
  ⟨{b.storage with len := b.storage.len+1},b.values.push value⟩

def Dense.pop (b : Dense) : Dense :=
  ⟨{b.storage with len := b.storage.len-1},b.values.pop⟩

theorem Dense.Valid.push {b : Dense} (h : b.Valid) (space : b.storage.len < b.storage.capacity) :
    (b.push x).Valid := by
  obtain ⟨phase,len,rd⟩ := h
  simp [Dense.Valid,Dense.push,Storage.readable,phase,len] at *
  grind

theorem Dense.Valid.pop {b : Dense} (h : b.Valid) : b.pop.Valid := by
  obtain ⟨phase,len,rd⟩ := h
  simp [Dense.Valid,Dense.pop,Storage.readable,phase,len] at *
  grind

structure Library where
  reserve : Growth.Reallocator → Storage → UInt64 → Option Growth.Answer
  init : Growth.Reallocator → UInt64 → Option Growth.Answer
  drop : Retire

def Library.specified : Library :=
  ⟨fun alloc b n => if b.capacity < 2^64 then some (Growth.plan alloc b n 8) else none,
   fun alloc n => some (Growth.plan alloc Growth.vacant n 8),retire⟩

def Library.read (header : String) : Library :=
  ⟨fun alloc b n => if b.capacity < 2^64 then Growth.reserve header alloc b n 8 else none,
   fun alloc n => Growth.init header alloc n 8,fun b => (Header.read header).bind (·.link b)⟩

theorem Library.linked (sizes : Growth.checked header) (drops : Header.Checked header) :
    Library.read header = Library.specified := by
  unfold read specified
  congr 1
  · funext alloc b n
    split
    · exact Growth.reserves sizes (by assumption) (by decide)
    · rfl
  · funext alloc n
    exact Growth.initializes sizes (by decide)
  · funext b
    simp [drops.parsed,Header.links]

end Vive.C.Mapped.Vectors
