-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Aligned.Model
import Vive.C.Reader

/-! Read the cutoff, byte-size preflight, allocation, pointer
adjustment and saved-base operations before the return or free. -/
namespace Vive.C.Resources.Aligned

open Read (skip after)

private def field : Read Field
  | .name "bytes" :: ts => some (.bytes,ts)
  | .name "extra" :: ts => some (.extra,ts)
  | .name "alignment" :: ts => some (.alignment,ts)
  | .name "sizeof" :: .name "base" :: ts => some (.pointer,ts)
  | ts => (Scalar.Header.consume "sizeof(void *)" ts).map (.pointer,·)

@[inline] private def term (s : String) := after s field

private def reduction : Read UInt64 := do
  let n ← after "-" Read.number
  guard (n < 2^64)
  return n.toUInt64

private def layout : Read (Field × Field × UInt64 × Field) := do
  let gap ← term ")); if (!base) return NULL; unsigned char *data = (unsigned char *)base +"
  let mask ← term "; data += (-(uintptr_t)data) & ("
  let low ← reduction
  let save ← term "); memcpy(data -"
  skip ", &base, sizeof base); return data;"
  return (gap,mask,low,save)

private def allocate (header : String) : Option Allocate :=
  Read.function header "void" "*vv_rt_object_allocate" "size_t bytes, size_t alignment" do
    let base ← term "if (alignment <= _Alignof(max_align_t)) return vv_allocation_result(VV_REALLOC(NULL,"
    let more ← term ")); size_t extra = sizeof(void *) +"
    let sub ← reduction
    let size ← term "; if ("
    let available ← term "> SIZE_MAX -"
    let n ← term ") return NULL; void *base = vv_allocation_result(VV_REALLOC(NULL,"
    let addend ← term "+"
    let (gap,mask,low,save) ← layout
    return ⟨base,more,sub,size,available,n,addend,gap,mask,low,save⟩

private def deallocate (header : String) : Option Deallocate :=
  Read.function header "void" "vv_rt_object_deallocate" "void *data, size_t bytes, size_t alignment" do
    let tested ← term "(void)bytes; void *base = data; if ("
    let before ← term "> _Alignof(max_align_t)) memcpy(&base, (unsigned char *)data -"
    skip ", sizeof base); VV_FREE(base);"
    return ⟨tested,before⟩

def parse (header : String) : Option Program := do return ⟨← allocate header,← deallocate header⟩

def checked (header : String) := parse header == some expected

theorem parsed (valid : checked header) : parse header = some expected := eq_of_beq valid

end Vive.C.Resources.Aligned
