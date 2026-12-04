-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Growth.Model
import Vive.C.Scalar.Header.Tokens

namespace Vive.C.Resources.Growth
open Scalar (Tokens)
open Scalar.Header (consume complete functionTokens)

private def operand : Tokens → Option (Variable × Tokens)
  | .name "count" :: ts => some (.count,ts)
  | .name "elem_size" :: ts => some (.stride,ts)
  | .name "SIZE_MAX" :: ts => some (.limit,ts)
  | ts => (consume "buf->cap" ts).map (.capacity,·)

private def term (syntax_ : String) : StateT Tokens Option Variable := fun ts => (consume syntax_ ts).bind operand

private def tests : StateT Tokens Option Reserve := do
  return ⟨←term "if (",
    ←term "<=",
    ←term ") return true; if (",
    ←term ">",
    ←term "/",
    ←term ") return false; void *data = vv_allocation_result(vv_payload_reserve(buf->data, (size_t)",
    ←term "*",
    ←term ")); if (!data) return false; buf->data = data; buf->cap = (size_t)"⟩

/-- Read the entire reserve function, including the observed
    allocator result and the placement of each update after its
    null check. -/
def growth (header : String) : Option Reserve := do
  let ts ← functionTokens header "vv_buffer_reserve" "vv_buffer *buf, uint64_t count, size_t elem_size"
  let (reader,tail) ← tests.run ts
  complete "; return true; }" tail
  return reader

/-- The new descriptor starts vacant. Publication occurs only
    after the nested reservation has returned success. -/
def initial (header : String) : Option Init := do
  let ts ← functionTokens header "vv_buffer_init" "vv_buffer *out, uint64_t count, size_t elem_size"
  let (xs,ts) ← operand (← consume "vv_buffer buf = {NULL, 0, 0}; if (!vv_buffer_reserve(&buf," ts)
  let (w,ts) ← operand (← consume "," ts)
  complete ")) return false; *out = buf; return true; }" ts
  return ⟨xs,w⟩

def parse (header : String) : Option Library := do return ⟨←growth header,←initial header⟩
def checked (header : String) := parse header == some expected

def reserve (header : String) (alloc : Reallocator) (s : Storage) (n width : UInt64) :=
  (parse header).bind fun f => f.reserve.eval alloc s n width

def init (header : String) (alloc : Reallocator) (n width : UInt64) :=
  (parse header).bind fun f => f.start alloc n width

theorem read (valid : checked header) : parse header = some expected := eq_of_beq valid

end Vive.C.Resources.Growth
