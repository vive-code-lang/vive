-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Ordered.Offsets
import Vive.C.Reader
import Vive.C.Preprocessor

/-! Read the complete ordered copy helper. The control transfers,
    loop updates, source and destination bases, and temporary
    declaration must follow the grammar. Retain the five size
    expressions for the scalar interpreter. -/
namespace Vive.C.Copying.Ordered

open Read

@[inline] private def assign (name : String) : Read Scalar.Expr := arg ("size_t " ++ name ++ " =") <* skip ";"

private def entry : Read Unit := do
  skip "static inline void vv_copy_ordered(uint8_t *dst, const uint8_t *src, size_t n, size_t width, bool reverse) {"
  skip "if (dst == src || !n) return;"
  skip "uintptr_t source = (uintptr_t)src, target = (uintptr_t)dst;"
  skip "bool higher = target > source;"
  skip "uintptr_t distance = higher ? target - source : source - target;"
  skip "if (distance >= n) { vv_copy_disjoint(dst,src,n); return; }"
  skip "if (reverse == higher) { (memmove)(dst,src,n); return; }"

private def start : Read Scalar.Expr := do
  let first ← assign "first"
  skip "if (distance == 1 && width == 1) { (memset)(dst,src[first],n); return; }"
  skip "bool repeat = distance == width && n <= VV_SMALL_COPY_BYTES && n <= 16*width;"
  skip "if (distance >= width && !repeat) { vv_copy_disjoint(dst+first,src+first,distance);"
  skip "for (size_t done = distance; done < n; ) {"
  return first

private def body : Read Offsets := do
  entry
  let first ← start
  let size ← assign "count"
  let target ← assign "to"
  let source ← assign "from"
  skip "vv_copy_disjoint(dst+to,dst+from,count); done += count; } return; }"
  skip "for (size_t i = 0; i < n; i += width) {"
  let current ← assign "at"
  skip "if (repeat) vv_copy_disjoint(dst+at,src+first,width); else { uint8_t value[sizeof(uint64_t)];"
  skip "(memcpy)(value,src+at,width); (memcpy)(dst+at,value,width); } } }"
  return ⟨first,size,target,source,current⟩

def parse (header : String) : Option Offsets := do
  let text ← Scalar.Header.source (fun _ => none) header "vv_copy_ordered" "void"
  let selected ← Preprocessor.selectFrom {builtin := fun _ => none} [] text
  complete body (← Scalar.Lexer.tokenize (String.intercalate " " selected.lines))

end Vive.C.Copying.Ordered
