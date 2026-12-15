-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Scalars
import Vive.C.Mapped.Worker.Typedefs

/-! Read and execute transfers of consecutive word fields in flat
automatic C structs. The rest of the frame is disjoint from the
automatic struct or restricted struct parameter. -/
namespace Vive.C.Mapped.Body

structure Member where
  pack : Bool
  object : Nat
  label : String
  variable_ : Nat

def member (vs : Vars) : Scalar.Action → Option Member
  | .assign (.outer (.field p label)) (.load (.outer q)) => do
    return ⟨true,← vs.id? p,label,← vs.id? q⟩
  | .assign (.outer q) (.load (.outer (.field p label))) => do
    return ⟨false,← vs.id? p,label,← vs.id? q⟩
  | _ => none

/-- Parse every member assignment, retaining the source or destination
of each write in C statement order. -/
def transfer (vs : Vars) (f : Scalar.Fragment) : Option ProductMove := do
  guard f.declarations.isEmpty
  let ops ← f.body.mapM (member vs)
  let op :: more := ops | none
  let first ← memberIndex? op.label
  guard ((more.zipIdx (first+1)).all (fun (p,i) => p.pack == op.pack && p.object == op.object && p.label == memberName i))
  return ⟨op.pack,op.object,ops.map Member.variable_,first⟩

/-- A discriminant write or test and all payload transfers must
refer to the same struct. Member ordinals retain their physical order. -/
def tagged (vs : Vars) (f : Scalar.Fragment) : Option Block := do
  guard f.declarations.isEmpty
  let head :: tail := f.body | none
  let (place,tag,miss) ← match head with
    | .assign (.outer (.field p "tag")) (.literal _ (.ofNat tag)) => some (p,tag,none)
    | .branch (.unary .logicalNot (.binary .eq (.load (.outer (.field p "tag"))) (.literal _ (.ofNat tag)))) no =>
      some (p,tag,some no)
    | _ => none
  guard (tag < 256)
  let i ← vs.id? place
  let (first,ids) ← if tail.isEmpty then some (0,[]) else do
    let op ← transfer vs {f with body := tail}
    guard (op.pack == miss.isNone && i == op.object)
    pure (op.first,op.fields)
  return match miss with
    | none => .inject i tag first ids f.next
    | some no => .extract i first ids f.next (some (tag,no))

def ProductMove.typed (op : ProductMove) (vs : Vars) :=
  match vs.type? op.object with
  | some (.product _ (.fields k)) =>
    let fits := if op.pack then op.first == 0 && op.fields.length == k else decide (op.first + op.fields.length ≤ k)
    fits && op.fields.all (fun i => vs.type? i == some CType.word)
  | _ => false

def ProductMove.writes (op : ProductMove) := if op.pack then [op.object] else op.fields

def scalarWord (s : Cells) (i : Nat) : Option UInt64 :=
  match s i with
  | some (.word n) => some n
  | _ => none

def scatter (s : Cells) (dst : List Nat) (values : List UInt64) :=
  (dst.zip values).foldl (fun acc (i,w) => put acc i (.word w)) s

def ProductMove.run (op : ProductMove) (s : Cells) : Option Cells :=
  if op.pack then do
    let fields ← op.fields.mapM (scalarWord s)
    return put s op.object (.product fields)
  else do
    let .product fields ← s op.object | none
    guard (op.first + op.fields.length ≤ fields.length)
    return scatter s op.fields (fields.drop op.first)

end Vive.C.Mapped.Body
