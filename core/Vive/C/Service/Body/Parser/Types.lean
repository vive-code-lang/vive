-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.MemberNames
import Vive.C.Mapped.Worker.Parser.Declarations

/-! Types and named storage in a closed native service. Generated
struct aliases retain their C spelling for member and layout lookup.
An extra pointer on a formal denotes the caller's variable. -/
namespace Vive.C.Service.Body.Parser.Types
open Mapped.Body (CType Variable)
open Scalar (Tokens)

private def numbered (stem name : String) : Bool :=
  name.startsWith stem && (name.drop stem.length).toNat?.isSome

private def named (name : String) : Bool :=
  let base := unscoped name
  ["vv_slots","vv_compact","vv_mutbytes"].contains name ||
    ["vv_type_","vv_ref_","type_","ref_"].any (numbered · base) || name.startsWith "vv_obj_"

def typeName (ts : Tokens) : Option (CType × Tokens) := do
  let .name name :: rest := ts | none
  if named name then return (.object name,rest)
  guard (name != "const")
  Mapped.Body.Parser.typeName {} ts

def «variable» (param : Bool) (ts : Tokens) : Option (Variable × Tokens) := do
  let ts := match ts with | .name "const" :: rest => rest | _ => ts
  let (ty,rest) ← typeName ts
  let ((id,ptr),rest) ← Scalar.Parser.declarator (if param then .restricted else .valueOnly) rest
  return (⟨0,id,ty,ptr⟩,rest)

end Vive.C.Service.Body.Parser.Types
