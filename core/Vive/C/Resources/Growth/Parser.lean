-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Growth.Model
import Vive.C.Reader

namespace Vive.C.Resources.Growth
open Read (skip after)

private def operand : Read Variable
  | .name "count" :: ts => some (.count,ts)
  | .name "elem_size" :: ts => some (.stride,ts)
  | .name "SIZE_MAX" :: ts => some (.limit,ts)
  | ts => (Scalar.Header.consume "buf->cap" ts).map (.capacity,·)

@[inline] private def term (s : String) := after s operand

/-- The allocator must return a pointer before either update. -/
def growth (header : String) : Option Reserve :=
  Read.function header "bool" "vv_buffer_reserve" "vv_buffer *buf, uint64_t count, size_t elem_size" do
    let r : Reserve := ⟨← term "if (", ← term "<=", ← term ") return true; if (", ← term ">", ← term "/",
      ← term ") return false; void *data = vv_allocation_result(vv_payload_reserve(buf->data, (size_t)",
      ← term "*", ← term ")); if (!data) return false; buf->data = data; buf->cap = (size_t)"⟩
    skip "; return true;"
    return r

/-- Publish the vacant descriptor only after reservation. -/
def initial (header : String) : Option Init :=
  Read.function header "bool" "vv_buffer_init" "vv_buffer *out, uint64_t count, size_t elem_size" do
    let n ← term "vv_buffer buf = {NULL, 0, 0}; if (!vv_buffer_reserve(&buf,"
    let w ← term ","
    skip ")) return false; *out = buf; return true;"
    return ⟨n,w⟩

def parse (header : String) : Option Library := do return ⟨←growth header,←initial header⟩
def checked (header : String) := parse header == some expected

def reserve (header : String) (alloc : Reallocator) (s : Storage) (n width : UInt64) :=
  (parse header).bind fun f => f.reserve.eval alloc s n width

def init (header : String) (alloc : Reallocator) (n width : UInt64) :=
  (parse header).bind fun f => f.start alloc n width

theorem read (valid : checked header) : parse header = some expected := eq_of_beq valid

end Vive.C.Resources.Growth
