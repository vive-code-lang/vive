-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Slice
import Vive.C.Compaction.Worker.State
import Vive.C.Compaction.Layout

/-! Read the C functions that measure and borrow the cursor's tail.
Retain the operands of the subtraction, base adjustment, pointer
arithmetic and exposed length. The storage header supplies release. -/
namespace Vive.C.Compaction.Header
open Read

inductive Field where
  | len | cap | kept | read
  deriving DecidableEq, Repr

private def field : Read Field := do
  skip "cursor->"
  match ← named with
  | "storage" =>
    match ← after "." named with
    | "len" => return .len
    | "cap" => return .cap
    | _ => failure
  | "kept" => return .kept
  | "read" => return .read
  | _ => failure

structure Measure where
  upper : Field
  lower : Field
  deriving DecidableEq, Repr

private def measure (header : String) : Option Measure :=
  function header "size_t" "vv_compact_unread" "const vv_compact *cursor" do
    return ⟨← after "return" field, ← after "-" field <* skip ";"⟩

inductive Operand where
  | start | count | stride | len
  deriving DecidableEq, Repr

private def operand : Read Operand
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
  let product := Prod.mk <$> operand <*> after "*" operand
  let (_,test,(pos,size),n) ← C.Slice.read header
    (skip "start > len || count > len - start") operand product operand
  return ⟨test,pos,size,n⟩

structure Window where
  size : Field
  skip : Field
  deriving DecidableEq, Repr

private def window (header : String) : Option Window :=
  function header "bool" "vv_compact_slice_open"
    "vv_slice *out,const vv_compact *cursor,uint64_t start,uint64_t count,size_t stride" do
    let size ← after "if (start > vv_compact_unread(cursor)) return false; return vv_slice_open(out,cursor->storage.data," field
    let offset ← after "," field
    skip "+ (size_t)start,count,stride);"
    return ⟨size,offset⟩

structure Library where
  count : Measure
  slice : Slice
  open_ : Window
  deriving DecidableEq, Repr

def read (header : String) : Option Library := do
  return ⟨← measure header,← onSlice header,← window header⟩

def Library.expected : Library := ⟨⟨.len,.read⟩,⟨.count,.start,.stride,.count⟩,⟨.len,.read⟩⟩

structure Checked (header : String) where
  parsed : read header = some .expected
  storage : Resources.Header.Checked header
  view : C.Slice.fields <:+: (header.splitOn "\n").map String.trim

def inspect? (header : String) : Option (Checked header) := do
  let storage ← Resources.Header.inspect? header
  let fields ← C.Slice.layout? header
  if h : read header = some .expected then return ⟨h,storage,fields.down⟩
  none

end Vive.C.Compaction.Header
