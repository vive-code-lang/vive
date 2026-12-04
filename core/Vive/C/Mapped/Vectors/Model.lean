-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Vectors.Storage
import Vive.C.Resources.Contraction.Results

/-! Link the word-vector helper semantics to the selected runtime header. -/
namespace Vive.C.Mapped.Vectors

open Resources

structure Library where
  shrink : Growth.Reallocator → Storage → UInt64 → Option Contraction.Change
  reserve : Growth.Reallocator → Storage → UInt64 → Option Growth.Answer
  init : Growth.Reallocator → UInt64 → Option Growth.Answer
  drop : Retire

def Library.specified : Library :=
  ⟨fun alloc b n => if b.capacity < 2^64 ∧ b.len ≤ b.capacity then some (Contraction.plan alloc b n 8) else none,
   fun alloc b n => if b.capacity < 2^64 then some (Growth.plan alloc b n 8) else none,
   fun alloc n => some (Growth.plan alloc Growth.vacant n 8),retire⟩

def Library.read (header : String) : Library :=
  ⟨fun alloc b n => if b.capacity < 2^64 ∧ b.len ≤ b.capacity then Contraction.run header alloc b n 8 else none,
   fun alloc b n => if b.capacity < 2^64 then Growth.reserve header alloc b n 8 else none,
   fun alloc n => Growth.init header alloc n 8,fun b => (Header.read header).bind (·.link b)⟩

structure Headers (header : String) where
  sizes : Growth.checked header
  contraction : Contraction.checked header
  frees : Header.Checked header

def headers? (header : String) : Option (Headers header) := do
  if h : Growth.checked header ∧ Contraction.checked header then
    return ⟨h.1,h.2,← Header.inspect? header⟩
  else none

theorem Library.linked (h : Headers header) :
    Library.read header = Library.specified := by
  unfold read specified
  congr 1
  · funext alloc b n
    split
    · rename_i ok
      exact Contraction.contracts h.contraction h.frees ok.1 ok.2
    · rfl
  · funext alloc b n
    split
    · exact Growth.reserves h.sizes (by assumption) (by decide)
    · rfl
  · funext alloc n
    exact Growth.initializes h.sizes (by decide)
  · funext b
    simp [h.frees.parsed,Header.links]

end Vive.C.Mapped.Vectors
