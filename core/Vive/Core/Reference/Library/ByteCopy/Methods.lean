-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Write.Reader
import Vive.Core.Reference.Library.Adapter.Forward

namespace Vive.Core.Reference.Library.ByteCopy.Methods
open Adapter.Raw
variable [DecidableEq Instr]

private def buffer := "a byte buffer with length ≤ capacity < 2^64 and a source view of word-sized length"

def extend := (rule "ByteCopy.Append.Ordinary" buffer
  "appends the bytes in order, reserving once under the vector growth policy"
  "overflow or a denied reservation retains every resident and the capacity"
  "retains the source and records the exact reservation outcome" "bytes appended"
  Append.Ordinary Append.ordinary?).forward {width:=2} (fun _ => rfl)

def reserved := (rule "ByteCopy.Append.Reserved" buffer
  "appends the bytes in order up to and including the reserved capacity"
  "insufficient room retains every resident"
  "retains the source, capacity and memory" "bytes appended" Append.Reserved Append.reserved?).forward {width:=2} (fun _ => rfl)

def write := (rule "ByteCopy.Write.Request.spec"
  (buffer ++ ", a byte offset, a backed source and no vacant trailing region")
  "writes the source in order and keeps the surrounding bytes"
  "a gap, overflow or insufficient room retains every resident"
  "retains the index, source and capacity and restores all memory after closing the loan"
  "bytes written plus residents trimmed" Write.Request.spec Write.write?).forward {width:=3,copies:=[1]} (fun _ => rfl)

def registry : Registry
  | "vector_extend_bytes",[] => some extend
  | "vector_extend_bytes_reserved",[] => some reserved
  | "vector_write_bytes_reserved",[] => some write
  | _,_ => none

end Vive.Core.Reference.Library.ByteCopy.Methods
