-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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
  ["uint8_t","uint32_t","vv_buffer","vv_slots","vv_compact"].contains name ||
    ["vv_type_","vv_ref_","type_","ref_"].any (numbered · name) || name.startsWith "vv_obj_"

def supports : CType → Bool
  | .owner | .word | .flag | .text | .sequence => true
  | .object name => named name
  | .lowWord | .vector | .product .. => false

def typeName (ts : Tokens) : Option (CType × Tokens) := do
  let .name name :: rest := ts | none
  if named name then return (.object name,rest)
  guard (name != "const")
  Mapped.Body.Parser.typeName {} ts

def «variable» (param : Bool) (ts : Tokens) : Option (Variable × Tokens) := do
  let ts := match ts with | .name "const" :: rest => rest | _ => ts
  let (ty,rest) ← typeName ts
  let (ptr,rest) := match rest with
    | .symbol "*" :: .name "restrict" :: tail | .symbol "*" :: .name "VV_RESTRICT" :: tail
    | .symbol "*" :: tail => (true,tail)
    | tail => (false,tail)
  let .name id :: rest := rest | none
  guard ((param || !ptr) && Scalar.Lexer.identifier id)
  return (⟨0,id,ty,ptr⟩,rest)

end Vive.C.Service.Body.Parser.Types
