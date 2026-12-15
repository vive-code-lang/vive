-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Fields
import Vive.C.Mapped.Worker.Transfers
import Vive.C.Mapped.Worker.Typedefs

/-! Read and execute transfers of consecutive members in
automatic C structs. The rest of the frame is disjoint from the
automatic struct or restricted struct parameter. -/
namespace Vive.C.Mapped.Body

@[inline] def transferWith (slot : Scalar.Place → Option Nat) (f : Scalar.Fragment) : Option ProductMove := do
  let row ← Scalar.Fields.readWith slot f
  guard row.tag.isNone
  return ⟨row.pack,row.base,row.args,row.first⟩

private def stored : CType → Option String
  | .word => some "uint64_t"
  | .fixed r => some r.ctype
  | .flag => some "bool"
  | .product alias _ => some alias
  | _ => none

private def sameType (r : Thunk Resources.Registry) (a b : String) : Bool :=
  let root := fun n => (r.get.aliases.lookup n).getD n
  a == b || root a == root b

private def members (r : Thunk Resources.Registry) (alias : String) : Option (List String) := do
  let .product fields ← r.get.types.lookup alias | none
  return fields

private def inner (r : Thunk Resources.Registry) : Nat → String → Option String
  | 0,t => some t
  | n+1,t => do
    let [x] ← members r t | none
    inner r n x

def wrapMatches (vs : Vars) (r : Thunk Resources.Registry) (source depth : Nat) (paths : Transfers.Paths) (result : CType) : Bool :=
  match stored result, vs.type? source >>= stored with
  | some dst, some src =>
    (inner r depth dst).any (sameType r src) &&
    (Transfers.copy (members r) (fun t _ => t) src paths).isSome
  | _,_ => false

def memberMatches (vs : Vars) (r : Thunk Resources.Registry) (src : Nat) (path : List Nat) (dst : CType) :=
  (vs.type? src >>= stored).any fun alias =>
    (path.foldlM (fun name i => (members r name).bind (·[i]?)) alias).any fun name =>
      (stored dst).any (sameType r name)

def fieldsMatch (vs : Vars) (r : Thunk Resources.Registry) (types : List String) (first : Nat) (ids : List Nat) :=
  let expected := (types.drop first).take ids.length
  expected.length == ids.length && (ids.zip expected).all fun (i,ty) =>
    ((vs.type? i).bind stored).any (sameType r ty)

def ProductMove.typed (op : ProductMove) (vs : Vars) (r : Thunk Resources.Registry) :=
  match vs.type? op.object with
  | some (.product _ (.fields types)) =>
    (!op.pack || op.first == 0 && op.fields.length == types.length) && fieldsMatch vs r types op.first op.fields
  | _ => false

def ProductMove.writes (op : ProductMove) := if op.pack then [op.object] else op.fields

def scatter (s : Cells) (dst : List Nat) (values : List Datum) :=
  (dst.zip values).foldl (fun acc (i,v) => put acc i v) s

def ProductMove.run (op : ProductMove) (s : Cells) : Option Cells :=
  if op.pack then do
    let fields ← op.fields.mapM s
    return put s op.object (.product fields)
  else do
    let .product fields ← s op.object | none
    guard (op.first + op.fields.length ≤ fields.length)
    return scatter s op.fields (fields.drop op.first)

end Vive.C.Mapped.Body
