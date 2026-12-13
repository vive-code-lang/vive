-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Ordered.Offsets
import Vive.C.Scalar.Header.Tokens
import Vive.C.Preprocessor

/-! Read the complete ordered copy helper. The control transfers,
    loop updates, source and destination bases, and temporary
    declaration must follow the grammar. Retain the five size
    expressions for the scalar interpreter. -/
namespace Vive.C.Copying.Ordered

open Scalar.Header (consume complete)

private def assign (name : String) (ts : Scalar.Tokens) : Option (Scalar.Expr × Scalar.Tokens) := do
  let (e,.symbol ";" :: rest) ← Scalar.Parser.expression {} (← consume ("size_t " ++ name ++ " =") ts) | none
  return (e,rest)

private def params := "uint8_t *dst, const uint8_t *src, size_t n, size_t width, bool reverse"

private def entry (header : String) : Option Scalar.Tokens := do
  let body ← Scalar.Header.source (fun _ => none) header "vv_copy_ordered" "void"
  let selected ← Preprocessor.selectFrom {builtin := fun _ => none} [] body
  let ts ← Scalar.Lexer.tokenize (String.intercalate " " selected.lines)
  let ts ← consume ("static inline void vv_copy_ordered(" ++ params ++ ") {") ts
  let ts ← consume "if (dst == src || !n) return;" ts
  let ts ← consume "if (!vv_byte_ranges_overlap(dst,n,src,n)) { vv_copy_disjoint(dst,src,n); return; }" ts
  let ts ← consume "if (reverse == ((uintptr_t)dst > (uintptr_t)src)) { (memmove)(dst,src,n); return; }" ts
  let ts ← consume "size_t distance = reverse ? (uintptr_t)src - (uintptr_t)dst : (uintptr_t)dst - (uintptr_t)src;" ts
  return ts

private def element (ts : Scalar.Tokens) : Option Scalar.Expr := do
  let ts ← consume "for (size_t i = 0; i < n; i += width) {" ts
  let (current,ts) ← assign "at" ts
  let ts ← consume "if (repeat) vv_copy_disjoint(dst+at,src+first,width); else { uint8_t value[sizeof(uint64_t)];" ts
  complete "(memcpy)(value,src+at,width); (memcpy)(dst+at,value,width); } } }" ts
  return current

def parse (header : String) : Option Offsets := do
  let ts ← entry header
  let (first,ts) ← assign "first" ts
  let ts ← consume "if (distance == 1 && width == 1) { (memset)(dst,src[first],n); return; }" ts
  let ts ← consume "bool repeat = distance == width && n <= VV_SMALL_COPY_BYTES && n <= 16*width;" ts
  let ts ← consume "if (distance >= width && !repeat) {" ts
  let ts ← consume "vv_copy_disjoint(dst+first,src+first,distance);" ts
  let ts ← consume "for (size_t done = distance; done < n; ) {" ts
  let (size,ts) ← assign "count" ts
  let (target,ts) ← assign "to" ts
  let (source,ts) ← assign "from" ts
  let ts ← consume "vv_copy_disjoint(dst+to,dst+from,count); done += count; } return; }" ts
  let current ← element ts
  return ⟨first,size,target,source,current⟩

end Vive.C.Copying.Ordered
