-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Contraction.Model
import Vive.C.Resources.Header
import Vive.C.Reader

/-! Read the complete target expression, guarded free, and reallocation
through the returned pointer in the runtime header. -/
namespace Vive.C.Resources.Contraction

open Read (skip after)

private def field : Read Field
  | .name "floor" :: ts => some (.floor,ts)
  | .name "target" :: ts => some (.target,ts)
  | .name "stride" :: ts => some (.stride,ts)
  | .name "buf" :: .symbol "->" :: .name "len" :: ts => some (.length,ts)
  | .name "buf" :: .symbol "->" :: .name "cap" :: ts => some (.capacity,ts)
  | _ => none

@[inline] private def term (s : String) := after s field

private def bound (header : String) : Option Bound :=
  Read.function header "size_t" "vv_buffer_shrink_target" "const vv_buffer *buf, uint64_t floor" do
    let r : Bound := ⟨← term "if (floor >=", ← term ") return", ← term "; return floor >", ← term "? (size_t)", ← term ":"⟩
    skip ";"
    return r

def parse (header : String) : Option Library := do
  let select ← bound header
  Read.function header "bool" "vv_buffer_shrink_to" "vv_buffer *buf, uint64_t floor, size_t stride" do
    let same ← term "size_t target = vv_buffer_shrink_target(buf, floor); if (target =="
    let discard ← term ") return true; if (!"
    skip ") { vv_buffer_free(buf); return true; }"
    let count ← term "void *data = vv_allocation_result(VV_REALLOC(buf->data,"
    let width ← term "*"
    let published ← term ")); if (!data) return false; buf->data = data; buf->cap ="
    skip "; return true;"
    return ⟨select,same,discard,count,width,published⟩

def checked (header : String) := parse header == some expected

def run (header : String) (alloc : Growth.Reallocator) (s : Storage) (n width : UInt64) : Option Change := do
  let body ← parse header
  let api ← Header.read header
  body.execute api.link alloc s n width

end Vive.C.Resources.Contraction
