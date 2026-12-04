-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Contraction.Model
import Vive.C.Resources.Header

/-! Read the complete target expression, guarded free, and reallocation
through the returned pointer in the runtime header. -/
namespace Vive.C.Resources.Contraction

open Scalar (Tokens)
open Scalar.Header (consume complete functionTokens)

private def field : Tokens → Option (Field × Tokens)
  | .name "floor" :: ts => some (.floor,ts)
  | .name "target" :: ts => some (.target,ts)
  | .name "stride" :: ts => some (.stride,ts)
  | .name "buf" :: .symbol "->" :: .name "len" :: ts => some (.length,ts)
  | .name "buf" :: .symbol "->" :: .name "cap" :: ts => some (.capacity,ts)
  | _ => none

private def after (text : String) (ts : Tokens) := (consume text ts).bind field

private def bound (header : String) : Option Bound := do
  let ts ← functionTokens header "vv_buffer_shrink_target" "const vv_buffer *buf, uint64_t floor" "size_t"
  let (ceiling,ts) ← after "if (floor >=" ts
  let (kept,ts) ← after ") return" ts
  let (live,ts) ← after "; return floor >" ts
  let (high,ts) ← after "? (size_t)" ts
  let (low,ts) ← after ":" ts
  complete "; }" ts
  return ⟨ceiling,kept,live,high,low⟩

def parse (header : String) : Option Library := do
  let select ← bound header
  let ts ← functionTokens header "vv_buffer_shrink_to" "vv_buffer *buf, uint64_t floor, size_t stride"
  let ts ← consume "size_t target = vv_buffer_shrink_target(buf, floor);" ts
  let (same,ts) ← after "if (target ==" ts
  let (discard,ts) ← after ") return true; if (!" ts
  let ts ← consume ") { vv_buffer_free(buf); return true; }" ts
  let (count,ts) ← after "void *data = vv_allocation_result(VV_REALLOC(buf->data," ts
  let (width,ts) ← after "*" ts
  let (published,ts) ← after ")); if (!data) return false; buf->data = data; buf->cap =" ts
  complete "; return true; }" ts
  return ⟨select,same,discard,count,width,published⟩

def checked (header : String) := parse header == some expected

def run (header : String) (alloc : Growth.Reallocator) (s : Storage) (n width : UInt64) : Option Change := do
  let body ← parse header
  let api ← Header.read header
  body.execute api.link alloc s n width

end Vive.C.Resources.Contraction
