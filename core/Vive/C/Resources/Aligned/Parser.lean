-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Aligned.Model
import Vive.C.Scalar.Header.Tokens

/-! Read the cutoff, byte-size preflight, allocation, pointer
adjustment and saved-base operations before the return or free. -/
namespace Vive.C.Resources.Aligned

open Scalar (Tokens)
open Scalar.Header (functionTokens consume complete)

private def field : Tokens → Option (Field × Tokens)
  | .name "bytes" :: ts => some (.bytes,ts)
  | .name "extra" :: ts => some (.extra,ts)
  | .name "alignment" :: ts => some (.alignment,ts)
  | .name "sizeof" :: .name "base" :: ts => some (.pointer,ts)
  | ts => (consume "sizeof(void *)" ts).map (.pointer,·)

private def get (text : String) (ts : Tokens) := (consume text ts).bind field

private def number (ts : Tokens) : Option (UInt64 × Tokens) := do
  let .symbol "-" :: .number n :: ts := ts | none
  guard (n < 2^64)
  return (n.toUInt64,ts)

private def move (ts : Tokens) : Option (Field × Field × UInt64 × Field) := do
  let (gap,ts) ← get ")); if (!base) return NULL; unsigned char *data = (unsigned char *)base +" ts
  let (mask,ts) ← get "; data += (-(uintptr_t)data) & (" ts
  let (low,ts) ← number ts
  let (slot,ts) ← get "); memcpy(data -" ts
  complete ", &base, sizeof base); return data; }" ts
  return (gap,mask,low,slot)

private def allocate (header : String) : Option Allocate := do
  let ts ← functionTokens header "*vv_object_allocate" "size_t bytes, size_t alignment" "void"
  let (base,ts) ← get "if (alignment <= _Alignof(max_align_t)) return vv_allocation_result(VV_REALLOC(NULL," ts
  let (more,ts) ← get ")); size_t extra = sizeof(void *) +" ts
  let (sub,ts) ← number ts
  let (size,ts) ← get "; if (" ts
  let (available,ts) ← get "> SIZE_MAX -" ts
  let (n,ts) ← get ") return NULL; void *base = vv_allocation_result(VV_REALLOC(NULL," ts
  let (addend,ts) ← get "+" ts
  let (gap,mask,low,save) ← move ts
  return ⟨base,more,sub,size,available,n,addend,gap,mask,low,save⟩

private def deallocate (header : String) : Option Deallocate := do
  let ts ← functionTokens header "vv_object_deallocate" "void *data, size_t bytes, size_t alignment" "void"
  let (tested,ts) ← get "(void)bytes; void *base = data; if (" ts
  let (before,ts) ← get "> _Alignof(max_align_t)) memcpy(&base, (unsigned char *)data -" ts
  complete ", sizeof base); VV_FREE(base); }" ts
  return ⟨tested,before⟩

def parse (header : String) : Option Program := do return ⟨← allocate header,← deallocate header⟩

def checked (header : String) := parse header == some expected

theorem parsed (valid : checked header) : parse header = some expected := eq_of_beq valid

end Vive.C.Resources.Aligned
