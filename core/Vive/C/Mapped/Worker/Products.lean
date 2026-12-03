-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Scalars

/-! Flat automatic C structs. A complete typedef gives the number of
uint64_t members in declaration order. Each assignment names a member
at that ordinal. The rest of the host frame is disjoint from the
automatic struct or restricted struct parameter. -/
namespace Vive.C.Mapped.Body

abbrev Products := List (String × Nat)

def memberName (i : Nat) := "f" ++ toString i

private def members (ordinal : Nat) : Scalar.Tokens → Option (String × Nat)
  | .name "uint64_t" :: .name field :: .symbol ";" :: ts =>
    if field == memberName ordinal then members (ordinal+1) ts else none
  | [.symbol "}",.name alias,.symbol ";"] =>
    if ordinal > 0 && Scalar.Lexer.identifier alias then some (alias,ordinal) else none
  | _ => none

def typedef (text : String) : Option (String × Nat) := do
  let .name "typedef" :: .name "struct" :: .symbol "{" :: ts ← Scalar.Lexer.tokenize text | none
  members 0 ts

def products (declarations : List String) : Products := declarations.filterMap typedef

theorem declared (hit : (alias,k) ∈ products texts) : ∃ text ∈ texts, typedef text = some (alias,k) :=
  List.mem_filterMap.mp hit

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
  let op ← ops.head?
  guard (ops.zipIdx.all (fun (p,i) => p.pack == op.pack && p.object == op.object && p.label == memberName i))
  return ⟨op.pack,op.object,ops.map Member.variable_⟩

def ProductMove.typed (op : ProductMove) (vs : Vars) :=
  match vs.type? op.object with
  | some (.product _ k) => op.fields.length == k && op.fields.all (fun i => vs.type? i == some CType.word)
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
    guard (fields.length == op.fields.length)
    return scatter s op.fields fields

end Vive.C.Mapped.Body
