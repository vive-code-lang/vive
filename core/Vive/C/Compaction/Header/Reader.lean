-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Header
import Vive.C.Compaction.Worker.State
import Vive.C.Compaction.Layout

/-! Read the C functions that measure and borrow the cursor's tail.
Retain the operands of the subtraction, base adjustment, pointer
arithmetic and exposed length. The storage header supplies release. -/
namespace Vive.C.Compaction.Header
open Scalar (Tokens)
open Scalar.Header (consume complete functionTokens)

inductive Field where
  | len | cap | kept | read
  deriving DecidableEq, Repr

private def field (ts : Tokens) : Option (Field × Tokens) := do
  for (fn,txt) in [(Field.len,"storage.len"),(.cap,"storage.cap"),(.kept,"kept"),(.read,"read")] do
    if let some tail := consume ("cursor->" ++ txt) ts then return (fn,tail)
  none

structure Measure where
  upper : Field
  lower : Field
  deriving DecidableEq, Repr

private def measure (header : String) : Option Measure := do
  let tokens ← functionTokens header "vv_compact_unread" "const vv_compact *cursor" "size_t"
  let (hi,ts) ← field (←consume "return" tokens)
  let (lo,ts) ← field (←consume "-" ts)
  complete "; }" ts
  return ⟨hi,lo⟩

inductive Operand where
  | start | count | stride | len
  deriving DecidableEq, Repr

private def operand : Tokens → Option (Operand × Tokens)
  | .name "start" :: ts => some (.start,ts)
  | .name "count" :: ts => some (.count,ts)
  | .name "stride" :: ts => some (.stride,ts)
  | .name "len" :: ts => some (.len,ts)
  | _ => none

structure Slice where
  test : Operand
  offset : Operand
  stride : Operand
  count : Operand
  deriving DecidableEq, Repr

private def onSlice (header : String) : Option Slice := do
  let params := "vv_slice *out,const void *data,size_t len,uint64_t start,uint64_t count,size_t stride"
  let tokens ← functionTokens header "vv_slice_open" params
  let ts ← consume "if (start > len || count > len - start) return false; out->data =" tokens
  let (test,ts) ← operand ts
  let (pos,ts) ← operand (←consume "? (const unsigned char *)data + (size_t)" ts)
  let (size,ts) ← operand (←consume "*" ts)
  let (lenSlot,ts) ← operand (←consume ": NULL; out->len = (size_t)" ts)
  complete "; return true; }" ts
  return ⟨test,pos,size,lenSlot⟩

structure Window where
  size : Field
  skip : Field
  deriving DecidableEq, Repr

private def window (header : String) : Option Window := do
  let params := "vv_slice *out,const vv_compact *cursor,uint64_t start,uint64_t count,size_t stride"
  let tokens ← functionTokens header "vv_compact_slice_open" params
  let ts ← consume "if (start > vv_compact_unread(cursor)) return false; return vv_slice_open(out,cursor->storage.data," tokens
  let (size,ts) ← field ts
  let (skip,ts) ← field (←consume "," ts)
  complete "+ (size_t)start,count,stride); }" ts
  return ⟨size,skip⟩

structure Library where
  count : Measure
  slice : Slice
  open_ : Window
  deriving DecidableEq, Repr

def read (header : String) : Option Library := do
  return ⟨← measure header,← onSlice header,← window header⟩

def Library.expected : Library := ⟨⟨.len,.read⟩,⟨.count,.start,.stride,.count⟩,⟨.len,.read⟩⟩

def sliceFields := ["typedef struct vv_slice {","const void *data;","size_t len;","} vv_slice;"]

structure Checked (header : String) where
  parsed : read header = some .expected
  storage : Resources.Header.Checked header
  view : sliceFields <:+: (header.splitOn "\n").map String.trim

def inspect? (header : String) : Option (Checked header) := do
  let storage ← Resources.Header.inspect? header
  let fields ← Resources.Header.layout? header sliceFields
  if h : read header = some .expected then return ⟨h,storage,fields.down⟩
  none

end Vive.C.Compaction.Header
