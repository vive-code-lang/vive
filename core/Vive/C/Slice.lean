-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Reader
import Vive.C.Resources.Header

namespace Vive.C.Slice

def fields := ["typedef struct vv_slice {","const void *data;","size_t len;","} vv_slice;"]
def layout? (header : String) := Resources.Header.layout? header fields

/-- The compact cursor reader keeps individual fields. The object reader
    keeps scalar expressions. Both check the same casts and empty arm. -/
def read (header : String) (refused : Read α) (test : Read β) (offset : Read γ) (count : Read β) :=
  Read.function header "bool" "vv_slice_open"
    "vv_slice *out, const void *data, size_t len, uint64_t start, uint64_t count, size_t stride" do
    let no ← Read.after "if (" refused
    let nonempty ← Read.after ") return false; out->data =" test
    let pos ← Read.after "? (const unsigned char *)data + (size_t)" offset
    let n ← Read.after ": NULL; out->len = (size_t)" count
    Read.skip "; return true;"
    return (no,nonempty,pos,n)

end Vive.C.Slice
