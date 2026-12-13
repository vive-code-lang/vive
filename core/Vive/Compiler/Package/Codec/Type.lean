-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Tree
import Vive.Core.IR.ValueType
import Vive.Core.IR.FieldIdentity
import Vive.Core.IR.Interface

/-! Structured package type transport. A nested type is read only
    through smaller JSON values in named fields and argument arrays. -/
namespace Vive
open Lean
open scoped Compiler.Package.TreeCodec
deriving instance ToJson, FromJson for Core.IR.FieldIdentity
deriving instance ToJson, FromJson for Core.IR.InterfaceMember
deriving instance ToJson, FromJson for HostView.Element
deriving instance ToJson, FromJson for HostView.Kind
deriving instance ToJson, FromJson for IEEE.Precision
deriving instance ToJson, FromJson for Core.IR.WordWidth
deriving instance ToJson, FromJson for Core.IntRep
deriving instance ToJson, FromJson for Core.IntDomain
deriving instance ToJson, FromJson for Core.IntType

namespace Compiler.Package.TypeCodec
open Core (Ty)

open TreeCodec
private def element (name : String) (ty : Json) := object name [("elem",ty)]

def write : Ty → Json
  | .boolean => .str "boolean"
  | .word => .str "word"
  | .octet => .str "octet"
  | .owner => .str "owner"
  | .span => .str "span"
  | .bytes => .str "bytes"
  | .mutbytes => .str "mutbytes"
  | .packedBytes w f => object "packedBytes" [("writable",toJson w),("format",toJson f.spelling)]
  | .integer value => object "integer" [("domain",toJson value)]
  | .host value => object "host" [("kind",toJson value)]
  | .fp value => object "fp" [("p",toJson value)]
  | .var value => object "var" [("name",toJson value)]
  | .cell t => element "cell" (write t)
  | .buf t => element "buf" (write t)
  | .slots t => element "slots" (write t)
  | .compact t => element "compact" (write t)
  | .ref t => element "ref" (write t)
  | .slice t => element "slice" (write t)
  | .destinations t => element "destinations" (write t)
  | .destination t => element "destination" (write t)
  | .array n t => object "array" [("count",toJson n),("elem",write t)]
  | .arrayPrefix n t => object "arrayPrefix" [("count",toJson n),("elem",write t)]
  | .view w t => object "view" [("writable",toJson w),("elem",write t)]
  | .named name args =>
    let values := args.attach.toArray.map fun t => write t.val
    object "named" [("name",toJson name),("args",.arr values)]
decreasing_by
  all_goals try have := List.sizeOf_lt_of_mem t.property
  all_goals simp <;> omega

/-- Constructor priority for inputs carrying more than one tag. -/
private def alternatives := ["destination","fp","cell","buf","integer","host","var","ref",
  "compact","slots","slice","destinations","array","arrayPrefix","named","view","packedBytes"]

private def literal : String → Option Ty
  | "boolean" => some .boolean
  | "word" => some .word
  | "octet" => some .octet
  | "owner" => some .owner
  | "span" => some .span
  | "bytes" => some .bytes
  | "mutbytes" => some .mutbytes
  | _ => none

private def payload (read : Part j → Option Ty) (tag : String) (p : Part j) : Option Ty :=
  let child := fun _ : Unit => (p.field "elem").bind read
  match tag with
  | "integer" => (p.get "domain").map Ty.integer
  | "host" => (p.get "kind").map Ty.host
  | "fp" => (p.get "p").map Ty.fp
  | "var" => (p.get "name").map Ty.var
  | "cell" => (child ()).map Ty.cell
  | "buf" => (child ()).map Ty.buf
  | "slots" => (child ()).map Ty.slots
  | "compact" => (child ()).map Ty.compact
  | "ref" => (child ()).map Ty.ref
  | "slice" => (child ()).map Ty.slice
  | "destinations" => (child ()).map Ty.destinations
  | "destination" => (child ()).map Ty.destination
  | "array" => return .array (← p.get "count") (← child ())
  | "arrayPrefix" => return .arrayPrefix (← p.get "count") (← child ())
  | "view" => return .view (← p.get "writable") (← child ())
  | "packedBytes" => return .packedBytes (← p.get "writable") (← Core.PackedFormat.parse? (← p.get "format"))
  | "named" => return .named (← p.get "name") (← (← p.field "args").arguments read)
  | _ => none

def reader : TreeCodec.Reader Ty := ⟨alternatives,literal,payload⟩

instance : ToJson Ty := ⟨write⟩
instance : FromJson Ty := ⟨reader.read⟩
end Compiler.Package.TypeCodec
end Vive
