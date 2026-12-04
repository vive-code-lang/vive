-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Vectors.Storage
import Vive.C.Resources.Header

/-! Link the word-vector helper semantics to the selected runtime header. -/
namespace Vive.C.Mapped.Vectors

open Resources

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
