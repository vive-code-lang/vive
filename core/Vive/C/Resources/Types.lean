-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.MemberNames
import Vive.C.Objects.Declarations
import Vive.C.Resources.Shape
import Vive.C.Scalar.Header.Tokens

/-! Native record fields and fixed arrays. The member name fN
must agree with its declaration ordinal. The element type and
array extent come from the complete typedef. -/
namespace Vive.C.Resources

open Scalar (Tokens)

inductive Layout where
  | cell (routes : Nat)
  | product (types : List String)
  | object (fields : List Objects.Declarations.Field)
  | array (count : Nat) (elem : String)
  | arrayPrefix (array : String)
  | nullable (fields : List String)
  | tagged (width : String) (cases : List (List String))
  deriving Repr,DecidableEq

abbrev Types := List (String × Layout)
private def fields (offset : Nat) (acc : List String) : Tokens → Option (List String × Tokens)
  | .name ty :: .name field :: .symbol ";" :: ts =>
    if field = memberName offset then fields (offset+1) (ty :: acc) ts else none
  | .symbol "}" :: ts => if acc.isEmpty then none else some (acc.reverse,ts)
  | _ => none

private def alias_ (form : Layout) : Tokens → Option (String × Layout)
  | [.name alias,.symbol ";"] => if Scalar.Lexer.identifier alias then some (alias,form) else none
  | _ => none

private def arms : Nat → Nat → Tokens → Option (List (List String) × Tokens)
  | _,_,.symbol "}" :: .symbol ";" :: .symbol "}" :: rest => some ([],rest)
  | n+1,i,.name "struct" :: .symbol "{" :: ts => do
    let (row,.symbol ";" :: ts) ← fields i [] ts | none
    let (tail,rest) ← arms n (i+row.length) ts
    return (row :: tail,rest)
  | _,_,_ => none

private def tagged (discr : String) : Tokens → Option (String × Layout)
  | .name "union" :: .symbol "{" :: ts => do
    let (rows,rest) ← arms ts.length 0 ts
    alias_ (.tagged discr rows) rest
  | .symbol "}" :: rest => alias_ (.tagged discr []) rest
  | _ => none

private def product (ts : Tokens) : Option (String × Layout) := do
  let (row,tail) ← fields 0 [] ts
  alias_ (.product row) tail

private def structure_ : Tokens → Option (String × Layout)
  | .name "unsigned" :: .name "char" :: .name "unused" :: .symbol ";" :: .symbol "}" :: ts =>
    alias_ (.product []) ts
  | .name elem :: .name "data" :: .symbol "[" :: .number n :: .symbol "]" :: .symbol ";" :: .symbol "}" :: ts =>
    if 0 < n ∧ n < 2^63 then alias_ (.array n elem) ts else none
  | .name arr :: .name "f0" :: .symbol ";" :: .name "size_t" :: .name "len" :: .symbol ";" :: .symbol "}" :: ts =>
    alias_ (.arrayPrefix arr) ts
  | .name "union" :: .symbol "{" :: ts => do
    let ([fields],rest) ← arms ts.length 0 ts | none
    alias_ (.nullable fields) rest
  | .name disc :: .name "tag" :: .symbol ";" :: ts => tagged disc ts
  | ts => product ts

private def cellType (ts : Tokens) := do
  let ts ← Scalar.Header.consume "void *data;" ts
  if let .symbol "}" :: tail := ts then return ← alias_ (.cell 1) tail
  let .number routes :: ts ← Scalar.Header.consume "uintptr_t link[" ts | none
  let rest ← Scalar.Header.consume "<= _Alignof(void *) ? 1 : 2]; }" ts
  alias_ (.cell routes) rest

private def native : Tokens → Option (String × Layout)
  | .name "typedef" :: .name "union" :: .symbol "{" :: ts => cellType ts
  | .name "__extension__" :: .name "typedef" :: .name "struct" :: ts
  | .name "typedef" :: .name "struct" :: ts => do
    let (_, .symbol "{" :: fields) := Objects.Declarations.Parser.align ts | none
    structure_ fields
  | _ => none

private def physical (ts : Tokens) : Option (String × Layout) := do
  let (desc,alias) ← Objects.Declarations.Parser.form ts
  match desc with
  | .array elem count => return (alias,.array count elem)
  | .record _ fields => return (alias,.object fields)

def typedef (ts : Tokens) := native ts <|> physical ts

inductive Origin where
  | issued (definition : Layout)
  | header (kind : Kind)
  deriving Repr,DecidableEq

def Types.origin (ts : Types) : String → Option Origin
  | "vv_buffer" => some (.header .buffer)
  | "vv_slots" => some (.header .slots)
  | "vv_compact" => some (.header .compact)
  | name => (ts.lookup name).map Origin.issued

theorem origin_issued (h : Types.origin ts alias = some (.issued t)) : ts.lookup alias = some t := by
  unfold Types.origin at h
  split at h <;> simp_all

theorem origin_header (h : Types.origin ts alias = some (.header k)) : alias = k.cType := by
  unfold Types.origin at h
  cases k <;> split at h <;> simp_all [Kind.cType]

mutual
def Types.fits (types : Types) : Shape → String → Bool
  | .atom name,alias | .link _ name,alias => alias == name
  | .word,alias => alias == "uint64_t"
  | .owner,alias => alias == "vv_owner"
  | .array n elem,alias => match types.lookup alias with
    | some (.array m name) => m == n && types.fits elem name
    | _ => false
  | .arrayPrefix n elem,alias => match types.lookup alias with
    | some (.arrayPrefix arr) => match types.lookup arr with
      | some (.array m name) => m == n && types.fits elem name
      | _ => false
    | _ => false
  | .product members,alias => match types.lookup alias with
    | some (.product fields) => types.members members fields
    | some (.object fields) => types.members members (fields.map (·.type_))
    | _ => false
  | .fixed rows,alias => match types.lookup alias with
    | some (.array n elem) => types.members rows (List.replicate n elem)
    | _ => false
  | .nullable _ _ fields,alias => match types.lookup alias with
    | some (.nullable row) => types.members fields row
    | _ => false
  | .tagged rows,alias => match types.lookup alias with
    | some (.tagged tag arms) => tag == discriminant rows && types.casesFit rows arms
    | _ => false
  | .cell cast _ elem,alias => (types.lookup alias).any (fun l => l matches .cell _) && types.fits elem cast
  | .store k cast _ elem,alias => alias == k.cType && types.fits elem cast

def Types.casesFit (types : Types) : Shapes → List (List String) → Bool
  | .nil,[] => true
  | .cons (.product .nil) rest,fields => types.casesFit rest fields
  | .cons (.product ts) rest,x :: xs => types.members ts x && types.casesFit rest xs
  | _,_ => false

def Types.members (types : Types) : Shapes → List String → Bool
  | .nil,[] => true
  | .cons t ts,f :: fs => types.fits t f && types.members ts fs
  | _,_ => false
end

end Vive.C.Resources
