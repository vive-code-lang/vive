-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Core.Reference.Library.ByteCopy.Write.Reader
import Vive.Core.Reference.Library.ByteCopy.Window.Reader
import Vive.Compiler.Correspondence.Equality

namespace ViveProofs.Libraries.Authored.Catalog.ByteTransfer
open Vive.Core.Reference.Library.ByteCopy

private def views := "two backed, separated views of word-sized lengths, with an externally writable destination"
private def held := "retains the inputs and all memory outside the copied range"

def copy (bulk : Bool) := rule "ByteCopy.Transfer.Request.spec" views
  "copies the source bytes in order to the destination prefix and returns their count"
  "a short destination leaves memory unchanged and the count vacant"
  held "bytes copied" Transfer.Request.spec (if bulk then Transfer.Bulk.bulk? else Transfer.copy?)

def window := rule "ByteCopy.Window.Request.spec" (views ++ ", two byte offsets and a count")
  "copies the source window into the destination window"
  "a mathematical endpoint beyond either view leaves memory unchanged"
  held "bytes copied" Window.Request.spec Window.range?

private def buffer := "a byte buffer with length ≤ capacity < 2^64 and a source view of word-sized length"

def extend := rule "ByteCopy.Append.Ordinary" buffer
  "appends the bytes in order, reserving once under the vector growth policy"
  "overflow or a denied reservation retains every resident and the capacity"
  "retains the source and records the exact reservation outcome" "bytes appended"
  Append.Ordinary Append.ordinary?

def reserved := rule "ByteCopy.Append.Reserved" buffer
  "appends the bytes in order up to and including the reserved capacity"
  "insufficient room retains every resident"
  "retains the source, capacity and memory" "bytes appended" Append.Reserved Append.reserved?

def write := rule "ByteCopy.Write.Request.spec"
  (buffer ++ ", a byte offset, a backed source and no vacant trailing region")
  "writes the source in order and keeps the surrounding bytes"
  "a gap, overflow or insufficient room retains every resident"
  "retains the index, source and capacity and restores all memory after closing the loan"
  "bytes written plus residents trimmed" Write.Request.spec Write.write?

def registry : Registry
  | "vector_extend_bytes",[] => some extend
  | "vector_extend_bytes_reserved",[] => some reserved
  | "vector_write_bytes_reserved",[] => some write
  | "byte_copy",[] => some (copy false)
  | "byte_copy_bulk",[] => some (copy true)
  | "byte_copy_range",[] => some window
  | _,_ => none

end ViveProofs.Libraries.Authored.Catalog.ByteTransfer
