-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.FromToJson
import Vive.Core.IR.Declarations

/-! Structured package type transport. A nested type is read only
    through smaller JSON values in named fields and argument arrays. -/
namespace Vive
open Lean
deriving instance ToJson, FromJson for HostView.Element
deriving instance ToJson, FromJson for HostView.Kind
deriving instance ToJson, FromJson for IEEE.Precision
deriving instance ToJson, FromJson for Core.IR.WordWidth
deriving instance ToJson, FromJson for Core.IntRep
deriving instance ToJson, FromJson for Core.IntDomain

namespace Compiler.Package.TypeCodec
open Core (Ty)

private def object (name : String) (fields : List (String × Json)) := Json.mkObj [(name,Json.mkObj fields)]
private def element (name : String) (ty : Json) := object name [("elem",ty)]

mutual
  def write : Ty → Json
    | .boolean => .str "boolean"
    | .word => .str "word"
    | .octet => .str "octet"
    | .owner => .str "owner"
    | .span => .str "span"
    | .bytes => .str "bytes"
    | .mutbytes => .str "mutbytes"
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
    | .view w t => object "view" [("writable",toJson w),("elem",write t)]
    | .named name args => object "named" [("name",toJson name),("args",.arr (writeArgs args).toArray)]

  def writeArgs : List Ty → List Json
    | [] => []
    | t :: ts => write t :: writeArgs ts
end


private abbrev Tree := RBNode String (fun _ => Json)

private theorem smaller (tree : Tree) (hit : tree.find compare k = some v) : sizeOf v < sizeOf tree := by
  induction tree with
  | leaf => simp [RBNode.find] at hit
  | node c l key value r left right =>
    simp only [RBNode.find] at hit
    cases h : compare k key
    · simp [h] at hit
      have := left hit
      simp; omega
    · simp [h] at hit
      subst v
      simp; omega
    · simp [h] at hit
      have := right hit
      simp; omega

private def field : Json → String → Option Json
  | .obj tree,n => tree.find compare n
  | _,_ => none

private theorem field_lt (hit : field j n = some v) : sizeOf v < sizeOf j := by
  cases j <;> try contradiction
  rename_i tree
  have := smaller tree hit
  simp; omega

private abbrev Part (j : Json) := {v : Json // sizeOf v < sizeOf j}

private def member (j : Json) (key : String) : Option (Part j) :=
  match h : field j key with
  | none => none
  | some v => some ⟨v,field_lt h⟩

private def Part.field (p : Part j) (key : String) : Option (Part j) :=
  (member p.val key).map fun child => ⟨child.val,Nat.lt_trans child.property p.property⟩

private def Part.get [FromJson α] (p : Part j) (key : String) : Option α :=
  (TypeCodec.field p.val key).bind fun v => (fromJson? v).toOption

private theorem item_lt {xs : Array Json} (m : v ∈ xs.toList) : sizeOf v < sizeOf (Json.arr xs) := by
  have := Array.sizeOf_lt_of_mem (Array.mem_toList.mp m)
  simp; omega

private def Part.arguments (p : Part j) (read : Part j → Option Ty) : Option (List Ty) :=
  match eq : p.val with
  | .arr args => args.toList.attach.mapM fun t => read ⟨t.val,Nat.lt_trans (item_lt t.property) (eq ▸ p.property)⟩
  | _ => none

/-- Constructor priority for inputs carrying more than one tag. -/
private def alternatives := ["destination","fp","cell","buf","integer","host","var","ref",
  "compact","slots","slice","destinations","array","named","view"]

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
  | "view" => return .view (← p.get "writable") (← child ())
  | "named" => return .named (← p.get "name") (← (← p.field "args").arguments read)
  | _ => none

private def layer (j : Json) (read : Part j → Option Ty) : Option Ty :=
  let pick := fun tag => (member j tag).bind (payload read tag)
  match j with
  | .str key => literal key
  | .obj (.node _ .leaf key _ .leaf) => pick key
  | .obj _ => alternatives.findSome? pick
  | _ => none

def decode (j : Json) : Option Ty := layer j fun child => decode child.val
termination_by sizeOf j
decreasing_by exact child.property

def read (j : Json) : Except String Ty :=
  match decode j with
  | some t => .ok t
  | none => .error "no inductive constructor matched"

instance : ToJson Ty := ⟨write⟩
instance : FromJson Ty := ⟨read⟩
end Compiler.Package.TypeCodec
end Vive
