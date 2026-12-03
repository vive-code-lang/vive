-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Layout

namespace Vive.C.Objects
namespace Declarations
open Scalar (Tokens)

structure Field where
  type_ : String
  alias : String
  deriving DecidableEq, Repr

inductive Form where
  | array (element : String) (count : Nat)
  | record (aligned : Nat) (fields : List Field)
  deriving DecidableEq, Repr

structure Declaration where
  name : String
  form : Form
  geometry : Core.ObjectShape.Layout
  deriving Repr

abbrev Registry := List Declaration

def lookup (registry : Registry) (name : String) := registry.find? (·.name == name)

namespace Parser

private def fields (ordinal : Nat) : Tokens → Option (List Field × Tokens)
  | .name "union" :: .symbol "{" :: .name ty :: .name primary :: .symbol ";" ::
    .name alt :: .name alias :: .symbol ";" :: .symbol "}" :: .symbol ";" :: rest => do
    guard (ty == alt && primary == "f" ++ toString ordinal && alias.startsWith "field_")
    let (fs,ts) ← fields (ordinal+1) rest
    return (⟨ty,alias⟩ :: fs,ts)
  | ts => some ([],ts)

private def align : Tokens → Nat × Tokens
  | .name "__attribute__" :: .symbol "(" :: .symbol "(" :: .name "aligned" :: .symbol "(" ::
    .number n :: .symbol ")" :: .symbol ")" :: .symbol ")" :: rest => (n,rest)
  | ts => (1,ts)

private def record : Tokens → Option (List Field × Tokens)
  | .name "unsigned" :: .name "char" :: .name "unused" :: .symbol ";" :: rest => some ([],rest)
  | ts => do
    let (fs,rest) ← fields 0 ts
    guard (!fs.isEmpty)
    return (fs,rest)

def form : Tokens → Option (Form × String)
  | .name "typedef" :: .name "struct" :: ts => do
    let (n,.symbol "{" :: ts) := align ts | none
    let (f,tail) ← match ts with
      | .name ty :: .name "data" :: .symbol "[" :: .number count :: .symbol "]" :: .symbol ";" :: rest => do
        guard (n == 1)
        some (Form.array ty count,rest)
      | _ => do
        let (fs,rest) ← record ts
        some (Form.record n fs,rest)
    let [.symbol "}",.name name,.symbol ";"] := tail | none
    guard (Scalar.Lexer.identifier name)
    return (f,name)
  | _ => none

inductive Metric where
  | size | alignment | offset (field : Nat)
  deriving DecidableEq, Repr

def diagnostic := ", \"Vive C object layout\");"

private def metric (name : String) (cpp : Bool) : Tokens → Option Metric
  | [.name op,.symbol "(",.name ty,.symbol ")"] => do
    guard (ty == name)
    if op == "sizeof" then return .size
    guard (op == if cpp then "alignof" else "_Alignof")
    return .alignment
  | [.name "offsetof",.symbol "(",.name ty,.symbol ",",.name field,.symbol ")"] => do
    guard (ty == name)
    return .offset (← ordinal field)
  | _ => none

def assertion (name : String) (cpp : Bool) (line : String) : Option (Metric × Nat) := do
  guard (line.endsWith diagnostic)
  let .name assert_ :: .symbol "(" :: ts ← Scalar.Lexer.tokenize (line.dropRight diagnostic.length) | none
  guard (assert_ == if cpp then "static_assert" else "_Static_assert")
  let .number n :: .symbol "==" :: rest := ts.reverse | none
  return (← metric name cpp rest.reverse,n)

private def numbers (i : Nat) : List (Metric × Nat) → Option (List Nat)
  | [] => some []
  | (.offset j,n) :: xs => if i = j then (numbers (i+1) xs).map (n :: ·) else none
  | _ => none

def geometry (name : String) (cpp : Bool) (lines : List String) : Option Core.ObjectShape.Layout := do
  let (.size,n) :: (.alignment,a) :: offsets ← lines.mapM (assertion name cpp) | none
  return ⟨n,a,← numbers 0 offsets⟩

private theorem numbers_spec (h : numbers i xs = some offsets) :
    xs = (offsets.zipIdx i).map fun (off,k) => (.offset k,off) := by
  induction xs generalizing i offsets with
  | nil => cases h; rfl
  | cons x xs ih =>
    obtain ⟨k,n⟩ := x
    cases k <;> try contradiction
    rename_i j
    rw [numbers] at h
    split at h <;> try contradiction
    rename_i e
    subst j
    obtain ⟨os,found,rfl⟩ := Option.map_eq_some'.mp h
    rw [ih found]
    rfl

def metrics (l : Core.ObjectShape.Layout) : List (Metric × Nat) :=
  (.size,l.size) :: (.alignment,l.alignment) :: l.offsets.zipIdx.map fun (k,i) => (.offset i,k)

theorem geometry_spec (h : geometry name cpp rows = some l) :
    rows.mapM (assertion name cpp) = some (metrics l) := by
  unfold geometry at h
  obtain ⟨xs,parsed,tests⟩ := Option.bind_eq_some.mp h
  split at tests <;> try contradiction
  obtain ⟨_,checked,done⟩ := Option.bind_eq_some.mp tests
  cases done
  rw [parsed,numbers_spec checked]
  rfl

end Parser
end Declarations

end Vive.C.Objects
