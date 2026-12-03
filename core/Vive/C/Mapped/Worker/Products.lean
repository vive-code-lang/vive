-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Scalars

/-! Flat automatic C structs. A complete typedef gives the number of
uint64_t members in declaration order. Each assignment names a member
at that ordinal. The rest of the host frame is disjoint from the
automatic struct or restricted struct parameter. -/
namespace Vive.C.Mapped.Body

structure Products where
  declarations : List String := []
  entries : List (String × Nat) := []

def memberName (i : Nat) := "f" ++ toString i

private def members (ordinal : Nat) : Scalar.Tokens → Option ((String × Nat) × Scalar.Tokens)
  | .name "uint64_t" :: .name field :: .symbol ";" :: ts =>
    if field == memberName ordinal then members (ordinal+1) ts else none
  | .symbol "}" :: .name alias :: .symbol ";" :: ts =>
    if ordinal > 0 && Scalar.Lexer.identifier alias then some ((alias,ordinal),ts) else none
  | _ => none

private def sequence : Nat → Scalar.Tokens → Option (List (String × Nat))
  | _,[] => some []
  | n+1,.name "typedef" :: .name "struct" :: .symbol "{" :: ts => do
    let (entry,tail) ← members 0 ts
    return entry :: (← sequence n tail)
  | _,_ => none

/-- A declaration section can contain consecutive typedefs. -/
def typedefs (text : String) : Option (List (String × Nat)) := do
  let ts ← Scalar.Lexer.tokenize text
  sequence ts.length ts

def products (ds : List String) : Products := ⟨ds,ds.flatMap (fun t => (typedefs t).getD [])⟩

theorem declared (hit : (alias,k) ∈ (products texts).entries) :
    ∃ text ∈ texts, ∃ entries, typedefs text = some entries ∧ (alias,k) ∈ entries := by
  obtain ⟨text,used,member⟩ := List.mem_flatMap.mp hit
  cases got : typedefs text with
  | none => simp [got] at member
  | some xs => exact ⟨text,used,xs,got,by simpa [got] using member⟩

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
  let first ← (op.label.drop 1).toNat?
  guard (ops.zipIdx.all (fun (p,i) => p.pack == op.pack && p.object == op.object && p.label == memberName (first+i)))
  return ⟨op.pack,op.object,ops.map Member.variable_,first⟩

def ProductMove.typed (op : ProductMove) (vs : Vars) :=
  match vs.type? op.object with
  | some (.product _ k) =>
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
