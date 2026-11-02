-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.HostView.Schema
import Vive.Identifier

namespace Vive.HostView.C

open Core

private def identifier (name : String) : String :=
  if Identifier.valid name && !name.startsWith "esc_" then name else
    "esc_" ++ String.intercalate "_" (name.toList.map fun c => toString c.toNat)

def tag (namePrefix name : String) := namePrefix ++ "host_" ++ identifier name

def member (name : String) := "field_" ++ identifier name

def ctype (namePrefix : String) : Kind → String
  | .text => "vv_bytes" | .slice _ => "vv_slice"
  | .record name => "const struct " ++ tag namePrefix name ++ " *"

/-- Accessors on C records use the declared field order. All nested records
    are borrowed pointers, including recursive schemas. -/
def declarations (namePrefix : String) (records : List Record) : List String :=
  records.map fun r =>
    let name := tag namePrefix r.name
    let fields := r.fields.map fun f =>
      let ty := match f.ty with | .host h => ctype namePrefix h | .boolean => "bool" | _ => "uint64_t"
      s!"  {ty} {member f.name};"
    let guard := "VIVE_DECL_" ++ name
    String.intercalate "\n" (["#ifndef " ++ guard, "#define " ++ guard, "struct " ++ name ++ " {"] ++
      (if fields.isEmpty then ["  unsigned char reserved;"] else fields) ++ ["};", "#endif"])

end Vive.HostView.C
