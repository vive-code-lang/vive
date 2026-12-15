-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Types
import Vive.Identifier

/-!
# Typed C objects on the observed service ABI

Object types have nominal struct tags or a pointer target. Member
offsets, alignment and tail padding are computed in declaration order.
The intrinsic layouts correspond to the observed LP64 runtime header.
-/
namespace Vive.C.Storage

inductive Ty where
  | named (name : String)
  | ptr (target : Ty) (readOnly : Bool)
  | array (element : Ty) (length : Nat)
  deriving DecidableEq, Repr

def Ty.sizeT := Ty.named "size_t"
def Ty.u64 := Ty.named "uint64_t"
def Ty.u8 := Ty.named "uint8_t"
def Ty.void := Ty.named "void"

structure Field where
  name : String
  ty : Ty
  offset : Nat
  deriving DecidableEq, Repr

inductive Form where
  | number (ty : Scalar.CType)
  | pointer (target : Ty) (readOnly : Bool)
  | array (element : Ty) (length : Nat)
  | record (name : String) (fields : List Field)
  deriving DecidableEq, Repr

structure Layout where
  size : Nat
  align : Nat
  form : Form
  deriving DecidableEq, Repr

def integer? (name : String) : Option Scalar.CType :=
  if name == "size_t" then some .u64 else Scalar.CType.parse? name

def Layout.ptr (target : Ty) (readOnly : Bool) : Layout := ⟨8,8,.pointer target readOnly⟩

private def descriptor (name : String) (target : Ty) (const_ : Bool) : Layout :=
  ⟨16,8,.record name [⟨"data",.ptr target const_,0⟩,⟨"len",.sizeT,8⟩]⟩

private def intrinsic (name : String) : Option Layout := do
  if let some n := integer? name then
    let size := (n.bits+7)/8
    return ⟨size,size,.number n⟩
  let raw := Ty.ptr .void false
  match name with
  | "vv_bytes" => return descriptor name .u8 true
  | "vv_slice" => return descriptor name .void true
  | "vv_buffer" =>
    return ⟨24,8,.record name [⟨"data",raw,0⟩,⟨"len",.sizeT,8⟩,⟨"cap",.sizeT,16⟩]⟩
  | "vv_slots" =>
    return ⟨32,8,.record name [⟨"data",raw,0⟩,⟨"used",.ptr .u8 false,8⟩,⟨"len",.sizeT,16⟩,⟨"cap",.sizeT,24⟩]⟩
  | "vv_owner" =>
    return ⟨40,8,.record name [⟨"data",.ptr .u64 false,0⟩,⟨"len",.sizeT,8⟩,
      ⟨"issued",.named "bool",16⟩,⟨"bank",.u64,24⟩,⟨"epoch",.u64,32⟩]⟩
  | "vv_compact" =>
    return ⟨40,8,.record name [⟨"storage",.named "vv_buffer",0⟩,⟨"kept",.sizeT,24⟩,⟨"read",.sizeT,32⟩]⟩
  | _ => none

abbrev Types := List (String × Layout)

def initial (observed : Bool) : Types := if observed then [] else [("vv_owner",descriptor "vv_owner" .u64 false)]

def Types.traced (ts : Types) := (ts.lookup "vv_owner").isNone

def Types.layout (ts : Types) : Ty → Option Layout
  | .array elem n => do
    let l ← ts.layout elem
    return ⟨n*l.size,l.align,.array elem n⟩
  | .ptr target flag => some (.ptr target flag)
  | .named "vv_owner" => ts.lookup "vv_owner" <|> intrinsic "vv_owner"
  | .named id => intrinsic id <|> ts.lookup id

def Types.size (ts : Types) (t : Ty) := (ts.layout t).map Layout.size

def Types.fields (ts : Types) (t : Ty) : Option (List Field) := do
  let .record _ fields := (← ts.layout t).form | none
  return fields

def Types.field (ts : Types) (t : Ty) (name : String) : Option Field := do
  (← ts.fields t).find? (·.name == name)

def Types.offset (ts : Types) (t : Ty) : List String → Option Nat
  | [] => some 0
  | part::more => do
    let f ← ts.field t part
    return f.offset + (← ts.offset f.ty more)

def Types.same (ts : Types) (x y : Ty) : Bool :=
  x == y || (ts.layout x).any (fun s => ts.layout y == some s)

private def subobject (ts : Types) (wanted : Ty) : Nat → Ty → Nat → Bool
  | 0,_,_ => false
  | n+1,ty,off =>
    if off == 0 && ts.same ty wanted then true else
    match ts.layout ty with
    | some {form := .array elem count,..} =>
      (ts.size elem).any fun size => off < count*size && subobject ts wanted n elem (off%size)
    | some {form := .record _ fields,..} => fields.any fun f =>
      f.offset ≤ off && off < f.offset + (ts.size f.ty).getD 0 && subobject ts wanted n f.ty (off-f.offset)
    | _ => false

/-- Every declared struct can add one record and one array level.
    The intrinsic chain is a cursor, its buffer and a scalar field. -/
abbrev Types.nesting (ts : Types) := 2*ts.length+3

/-- Unsigned character access also covers the object's representation. -/
def Types.allows (ts : Types) (root : Ty) (off : Nat) (wanted : Ty) : Bool :=
  (wanted == .u8 && off < (ts.size root).getD 0) || subobject ts wanted ts.nesting root off

def aligned (k a : Nat) := ((k+a-1)/a)*a

def Types.record (ts : Types) (name : String) (members : List (String × Ty)) : Option Layout := do
  guard (!members.isEmpty && allDistinct (members.map Prod.fst))
  let mut fields := []
  let mut bytes := 0
  let mut a := 1
  for (id,t) in members do
    let l ← ts.layout t
    let start := aligned bytes l.align
    fields := {name := id,ty := t,offset := start : Field} :: fields
    bytes := start + l.size
    a := max a l.align
  return ⟨aligned bytes a,a,.record name fields.reverse⟩

end Vive.C.Storage
