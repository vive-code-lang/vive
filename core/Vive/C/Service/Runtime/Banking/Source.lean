-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Banking.Parser

/-!
# Selecting typed bank declarations and definitions

The input includes runtime.h and runtime.c. The active types of
the row bank, pending count and first identity are read under the
same observation flag as the helper implementations.
-/
namespace Vive.C.Service.Runtime.Banking

structure Source where
  header : String
  body : String

namespace Parser
open Scalar.Header
open Read (skip)

private def layout (ls : List String) (mode : Bool) : Option Unit := do
  complete "struct vive_bank_pair { size_t pending; uint64_t first; };" (← Runtime.Parser.chunk ls "struct vive_bank_pair {")
  let row : Read Unit := do
    skip "struct vive_row { union { uint64_t word; struct { uint64_t *cells; uint64_t length;"
    if mode then skip "uint64_t epoch;"
    skip "} owner; } v; uint64_t bank; uint64_t next; struct vive_node *saved;"
    if mode then skip "struct vive_node *receipts;"
    skip "};"
  Read.complete row (← Runtime.Parser.chunk ls "struct vive_row {")

def units (text : Source) (mode : Bool) : Option (List String × List String) := do
  let header ← Runtime.Parser.active text.header mode (some "VIVE_NATIVE_RUNTIME_H")
  layout header.lines mode
  let body ← Runtime.Parser.active text.body mode
  let includes := body.includes.map Prod.fst
  guard (includes.contains "\"runtime.h\"" && includes.contains "<stdatomic.h>" && includes.contains "<pthread.h>")
  return (header.lines,body.lines)

def lines (text : Source) (mode : Bool) := (units text mode).map Prod.snd

def read (text : Source) (mode : Bool) : Option Kernel := do
  let ls ← lines text mode
  return ⟨← counter ls,← claim ls,← initializer ls⟩

end Parser

structure Certificate (text : Source) (mode : Bool) where
  kernel : Kernel
  read : Parser.read text mode = some kernel
  shape : kernel = .standard

def certify (text : Source) (mode : Bool) : Except String (Certificate text mode) :=
  match read : Parser.read text mode with
  | none => .error "unrecognized bank reservation layout or helper"
  | some kernel =>
    if eq : kernel = Kernel.standard then .ok ⟨kernel,read,eq⟩
    else .error "bank operands differ from the service contract"

end Vive.C.Service.Runtime.Banking
