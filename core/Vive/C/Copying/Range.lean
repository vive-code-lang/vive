-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Parser

namespace Vive.C.Copying
open Scalar.Header (functionTokens consume complete)

/-- Offsets and lengths are in elements until the range has passed the
    division guard. The worker supplies a positive element width. -/
def fits (maxSize dn sn first stop width : Nat) : Bool :=
  first < stop && stop ≤ dn && stop ≤ sn && stop ≤ maxSize / width

/-- Read the whole gate and its call to the existing byte transfer. -/
private def gate (header : String) : Option Unit := do
  let ts ← functionTokens header "vv_try_copy_range"
    "void *target, size_t dn, const void *input, size_t sn, uint64_t first, uint64_t stop, size_t width"
  let ts ← consume "if (first >= stop || stop > dn || stop > sn || stop > SIZE_MAX / width) return false;" ts
  let ts ← consume "size_t offset = first * width, bytes = (stop - first) * width;" ts
  let ts ← consume "uint8_t *dst = (uint8_t *)target + offset;" ts
  let ts ← consume "const uint8_t *src = (const uint8_t *)input + offset;" ts
  let ts ← consume "if (vv_byte_ranges_overlap(dst, bytes, src, bytes)) return false;" ts
  complete "vv_copy_disjoint(dst, src, bytes); return true; }" ts

def readRange (header : String) : Option Library :=
  (gate header).bind fun _ => read header

def RangeChecked (header : String) := readRange header = some expected
instance : Decidable (RangeChecked header) := by unfold RangeChecked; infer_instance

theorem RangeChecked.library (ok : RangeChecked header) : Checked header := by
  obtain ⟨_,_,lib⟩ := Option.bind_eq_some.mp ok
  exact lib

/-- Failure declines the optimization before writing. The parent
    descriptors supply valid base addresses and complete element spans. -/
def Library.tryRange (l : Library) (maxSize dn sn first stop width dst src : Nat)
    (overlap : Nat → Nat → Nat → Bool) (heap : Bytes α) : Option (Bytes α) := do
  guard (fits maxSize dn sn first stop width)
  let offset := first * width % (maxSize+1)
  let size := (stop-first) * width % (maxSize+1)
  guard (!overlap (dst+offset) (src+offset) size)
  return l.bytes maxSize size (src+offset) (dst+offset) heap

end Vive.C.Copying
