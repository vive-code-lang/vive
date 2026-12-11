-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Math
import Vive.Core.Native.CSignatures

/-! The caller-facing part of an export, shared by C and Rust. -/
namespace Vive.Core.Native

namespace HostABI

/-- The live inputs of an admitted host entry, in parameter order. -/
inductive Input where
  | boolean (index : Nat)
  | object (index : Nat) (ty : Ty)
  | address (index : Nat) (ty : Ty) (writable : Bool)
  | host (index : Nat) (kind : HostView.Kind)
  | span (index : Nat)
  | bytes (index : Nat) (writable : Bool)

structure ValueSignature where
  inputs : List Input
  fields : List (String × String)
  objects : List String

structure Interface where
  signature : String
  typedHeader : Option String := none
  emitHeader : Bool := false
  rustBinding : Option String := none
  valueSignature : Option ValueSignature := none

def Interface.declaration (i : Interface) := i.signature ++ ";"

def Interface.publicHeader (i : Interface) : String :=
  i.typedHeader.getD (resultIncludes ++ cLinkage i.declaration)

def Interface.header (i : Interface) : Option String :=
  if i.emitHeader then i.typedHeader else none

private def resultTypeStart (symbol : String) : String :=
  let guard := "VV_RESULT_TYPE_" ++ symbol
  String.intercalate "\n" ["#ifndef " ++ guard, "#define " ++ guard, "struct " ++ symbol ++ "_result {", "  bool ok;", ""]

def resultType (symbol : String) (fields : List String) :=
  resultTypeStart symbol ++ String.intercalate "\n" (fields ++ ["};", "#endif", ""])

def hostHeaderStart (symbol : String) := s!"#ifndef VV_HOST_API_{symbol}\n#define VV_HOST_API_{symbol}\n"

end HostABI

private def workerHeader (header : String) (ieee : Bool) : String :=
  s!"#include \"{header}\"\n#include <stdlib.h>\n#include <string.h>" ++
    (if ieee then "\n#include \"ieee.h\"" else "")

/-- Shared preamble for a group of independently rendered workers. -/
def exportHeader (ieee : Bool) : String := workerHeader "vive_core.h" ieee

/-- Layout types include the fields of nested aggregates. Sparse storage
    includes dense storage, which in turn includes the word and view helpers. -/
def Layout.exportHeader (l : Layout) (ieee : Bool) : String :=
  let header :=
    if l.types.any (· matches .slots _ | .destinations _) then "vive_slots.h"
    else if l.types.any (· matches .owner | .cell _ | .buf _ | .compact _) then "vive_buffers.h"
    else "vive_views.h"
  workerHeader header ieee

/-- Names used by the arithmetic support header and its generated libm calls. -/
def fpRuntimeSymbol (name : String) : Bool :=
  name.startsWith "vv_ieee_" || IEEE.mathRuntimeSymbol name

end Vive.Core.Native
