-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Range
import Vive.Core.Reference.ObjectCodec.Bits

namespace Vive.C.Copying
open Scalar.Header (functionTokens consume complete)
open Core.Reference.ObjectCodec (lane word)

/-- Read both the complete preflight and the active uniformity test.
    The two supported branches have different behavior. -/
def readFill (builtin : Bool) (header : String) : Option Bool := do
  let ts ← functionTokens header "vv_try_fill_range"
    "void *target, size_t dn, const void *value, uint64_t first, uint64_t stop, size_t width"
  let ts ← consume "if (first >= stop || stop > dn || stop > SIZE_MAX / width) return false;" ts
  let ts ← consume "int byte = vv_fill_byte(value, width); if (byte < 0) return false;" ts
  complete "(memset)((uint8_t *)target + first * width, byte, (stop - first) * width); return true; }" ts
  let ts ← functionTokens header "vv_fill_byte" "const void *src, size_t width" "int"
    (fun s => if s == "#if VV_HAS_BUILTIN(__builtin_constant_p)" then some builtin else none)
  if !builtin then
    complete "(void)src; (void)width; return -1; }" ts
    return false
  let ts ← consume "const unsigned char *p = (const unsigned char *)src; const unsigned char byte = p[0];" ts
  let ts ← consume "const uint64_t pattern = (UINT64_MAX / UINT8_MAX) * byte; uint64_t diff = 0;" ts
  let ts ← consume "for (; width > sizeof pattern; p += sizeof pattern, width -= sizeof pattern) {" ts
  let ts ← consume "uint64_t word; (memcpy)(&word, p, sizeof word); diff = diff | (word ^ pattern); }" ts
  let ts ← consume "uint64_t tail = pattern; (memcpy)(&tail, p, width);" ts
  let ts ← consume "bool uniform = (diff | (tail ^ pattern)) == 0;" ts
  complete "return __builtin_constant_p(uniform) && uniform ? byte : -1; }" ts
  return true

def FillChecked (header : String) := ∀ builtin, readFill builtin header = some builtin
instance : Decidable (FillChecked header) := by unfold FillChecked; infer_instance

def repeatedWord (byte : UInt8) : UInt64 := (0xffffffffffffffff / 255) * byte.toUInt64

/-- In a short final word the bytes beyond the input retain the pattern. -/
def difference (data : Bytes UInt8) (pattern : UInt64) (start width : Nat) (diff : UInt64) : UInt64 :=
  if width > 8 then
    let chunk := word (fun i => data (start+i)) 8
    difference data pattern (start+8) (width-8) (diff ||| (chunk ^^^ pattern))
  else
    let tail := word (fun i => if i < width then data (start+i) else lane pattern i) 8
    diff ||| (tail ^^^ pattern)
termination_by width

/-- A negative return declines the fill. Folding is a separate choice
    even on compilers that provide the builtin. -/
def color (builtin fold : Bool) (data : Bytes UInt8) (width : Nat) : Option UInt8 :=
  if builtin && fold && difference data (repeatedWord (data 0)) 0 width 0 == 0 then some (data 0) else none

def tryFill (builtin fold : Bool) (maxSize dn first stop width : Nat) (data : Bytes UInt8) :
    Option (Nat × Nat × UInt8) := do
  guard (fits maxSize dn dn first stop width)
  let byte ← color builtin fold data width
  return (first*width % (maxSize+1), (stop-first)*width % (maxSize+1), byte)

end Vive.C.Copying
