-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Math
import Vive.Core.Native.CSignatures

/-! The caller-facing part of an export, shared by C and Rust. -/
namespace Vive.Core.Native

namespace HostABI

/-- The live inputs of an admitted host entry, in parameter order. -/
inductive Input where
  | object (index : Nat) (ty : Ty)
  | address (index : Nat) (ty : Ty) (writable : Bool)
  | host (index : Nat) (kind : HostView.Kind)
  | span (index : Nat)
  | bytes (index : Nat) (writable : Bool)

/-- A Rust companion can name a nominal in its declaring worker's scope. -/
abbrev RustObjects := (String → String → String) → List String

structure ValueSignature where
  inputs : List Input
  fields : List (String × String)
  objects : RustObjects
  snapshots : Std.HashMap Ty String

structure Interface where
  signature : String
  typedHeader : Option String := none
  emitHeader : Bool := false
  rustBinding : Option String := none
  valueSignature : Option ValueSignature := none
  carrierSymbols : Thunk (List String) := Thunk.pure []

def checkCarriers (names : Thunk (List String)) (providers : List (String × Provider)) : Result Unit := do
  for (name,shape) in providers do
    if shape != .header && "vv_".isPrefixOf name && names.get.contains name then
      throw s!"foreign C symbol '{name}' conflicts with a host carrier or helper"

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

/-- Names used by the arithmetic support header and its generated libm calls. -/
def fpRuntimeSymbol (name : String) : Bool :=
  name.startsWith "vv_ieee_" || IEEE.mathRuntimeSymbol name

end Vive.Core.Native
